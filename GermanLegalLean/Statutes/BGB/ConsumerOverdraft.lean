import GermanLegalLean.Statutes.BGB.ConsumerLoanSubsequentInformation
import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.ConsumerOverdraft

open LoanObligations (LoanRef)
open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)
open ConsumerLoanFormAndContent (LaterNotice OlderIndefiniteCredit)
open ConsumerLoanPrecontractInformation (Medium)
open ConsumerLoanSubsequentInformation (RateAdjustment AdjustmentNotice ReferenceDeviation AuctionDeviation)

abbrev statementSource := "bgb.504.1.1.regular-monthly-account-information"
abbrev compensationSource := "bgb.504.1.2.no-prepayment-compensation"
abbrev rateSource := "bgb.504.1.3.section-493-three-only-for-rate-increases"
abbrev costsSource := "bgb.504.1.3.analogously-for-higher-agreed-costs"
abbrev cancellationSource := "bgb.504.2.1.advance-notice-after-full-or-partial-termination"
abbrev repaymentSource := "bgb.504.2.2.twelve-equal-interest-bearing-monthly-instalments"
abbrev earlySource := "bgb.504.2.2.borrower-may-opt-for-earlier-repayment"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

def precedes (earlier later : Moment) (source label : String) (sameTime : Evidence := .unknown) : Guard :=
  if sameMoment earlier later then fact source (label ++ " bei gleicher Zeitmarke") sameTime
  else .check label (earlier.noLaterThan later)

structure AccountRef where
  loan : LoanRef
  account : String
  deriving BEq, Repr

def AccountRef.subject (r : AccountRef) : String :=
  s!"Konto {r.account} und Darlehen {r.loan.loan} zwischen {r.loan.lender} und {r.loan.borrower}"

structure Arrangement where
  reference : AccountRef
  loan : ConsumerLoanScope.Facts
  granted : Observation
  legallyGrantedOverdraftOnCurrentAccount : Evidence := .unknown
  facilityAmountAgreed : Evidence := .unknown
  limit : Nat
  unit : String
  legacy : Assessment OlderIndefiniteCredit := .unknown
  deriving Repr

def Arrangement.grantAnchor (a : Arrangement) (atTime : Moment) (source : String) : Guard :=
  let c := a.loan.context
  .all [
    .check "Ein konkret eingeräumter positiver Höchstbetrag ist in derselben Währung bezeichnet"
      (!a.reference.account.isEmpty && 0 < a.limit && !a.unit.isEmpty),
    a.granted.seen atTime "Maßgeblicher Vertrag über die Einräumung der Überziehungsmöglichkeit ist geschlossen" [source],
    fact source "Rechtlich eingeräumtes Überziehungsrecht betrifft dieses laufende Konto und genau diesen Kredit"
      a.legallyGrantedOverdraftOnCurrentAccount,
    fact source "Darlehensgeber räumte ein Recht bis zum konkret vereinbarten Höchstbetrag ein" a.facilityAmountAgreed,
    (match a.granted.when?, ConsumerLoanPrecontractInformation.observedConclusion c with
     | some actual, .occurred legal =>
       if sameMoment actual legal then .top
       else fact source "Die zugeordnete Einräumung und der festgestellte Darlehensabschluss haben widersprechende Zeitmarken" .disputed
     | _, .disputed => fact source "Maßgeblicher ursprünglicher Einräumungsvertrag ist im Datumsbezug streitig" .disputed
     | _, _ => fact source "Rechtlicher Abschlusszeitpunkt des Einräumungsvertrags ist offen" .unknown)]

inductive ScopePart where
  | accountInformation | termination | counselling
  deriving BEq, Repr

def Arrangement.temporalScope (a : Arrangement) (atTime : Moment) (part : ScopePart) (source : String) : Guard :=
  let c := a.loan.context
  if !atTime.noLaterThan c.asOf then fact source "Die Darlehensakte reicht nicht bis zum maßgeblichen Zeitpunkt" .unknown
  else if c.relevantTimeEstablished == .yes && !ConsumerLoanScope.reformCutoff.noLaterThan c.atTime then
    a.legacy.guard source "Unbefristeter Altvertrag im Anwendungsbereich des Art. 229 § 71 Abs. 2 EGBGB" (fun prior => .all [
      (ConsumerLoanScope.previousScopeRule a.loan prior.prior).guard,
      fact source "Darlehen ist im früheren Rechtsstand ein unbefristetes Allgemein-Verbraucherdarlehen"
        prior.wasIndefiniteGeneralCreditUnderApplicableRules,
      fact source "Gerade die geprüfte Pflicht unterfällt der Übergangsausnahme"
        prior.namedIssueFallsUnderTransitionalException,
      .check "Konkreter Nachweis betrifft die Zeit ab Inkrafttreten"
        (ConsumerLoanScope.reformCutoff.noLaterThan atTime)])
  else
    match part with
    | .counselling => .all [c.formed, a.loan.anyConsumerLoan, .deny a.loan.preferentialImmovable]
    | _ => .all [c.formed, a.loan.withinScope .bgb504]

def Arrangement.scope (a : Arrangement) (atTime : Moment) (part : ScopePart) (source : String) : Guard :=
  a.loan.context.sameLoan a.reference.loan source "Überziehungsmöglichkeit" (.all [
    a.grantAnchor atTime source, a.temporalScope atTime part source])

/-- Die entsprechende Anwendung verwendet einen bezeugten §-505-Fall eines
    Allgemein-Verbraucherdarlehens nach § 505 Abs. 1 und 4. -/
structure CorrespondingScope where
  reference : AccountRef
  origin : Observation
  asOf : Moment
  equivalentApplicationFrom : Moment
  withinApplicableSection505 : Evidence := .unknown
  legallyEligibleTermination : Evidence := .unknown
  legallyRegularOverrun : Evidence := .unknown
  deriving Repr

def CorrespondingScope.scope (s : CorrespondingScope) (atTime : Moment) (part : ScopePart)
    (source : String) : Guard :=
  if !atTime.noLaterThan s.asOf then fact source "Akte der geduldeten Überziehung reicht nicht bis zum geprüften Zeitpunkt" .unknown
  else .all [
    .check "Konto und zwei verschiedene Darlehensparteien sind bezeichnet"
      (!s.reference.account.isEmpty && !s.reference.loan.loan.isEmpty && !s.reference.loan.lender.isEmpty &&
        !s.reference.loan.borrower.isEmpty && s.reference.loan.lender != s.reference.loan.borrower),
    s.origin.seen atTime "Konkrete Grundlage der geduldeten Überziehung ist bezeugt" [source],
    .check "Geprüfter Vorgang fällt in den gesetzlich beurteilten Geltungszeitraum der entsprechenden Anwendung"
      (s.equivalentApplicationFrom.noLaterThan atTime),
    fact source "Anwendbarer § 505 erfasst dieses Allgemein-Verbraucherdarlehen nach Absatz 1"
      s.withinApplicableSection505,
    match part with
    | .accountInformation => .bottom
    | .termination => fact source "Gerade die bezeichnete Beendigung oder Kürzung fällt unter § 505 Abs. 5"
        s.legallyEligibleTermination
    | .counselling => fact source "Bei dieser geduldeten Überziehung liegt der besondere §-505-Beratungsauslöser vor"
        s.legallyRegularOverrun]

inductive Application where
  | granted (terms : Arrangement)
  | section505 (corresponding : CorrespondingScope)
  deriving Repr

def Application.reference : Application → AccountRef
  | .granted a => a.reference | .section505 c => c.reference

def Application.asOf : Application → Moment
  | .granted a => a.loan.context.asOf | .section505 c => c.asOf

def Application.scope (a : Application) (reference : AccountRef) (atTime : Moment)
    (part : ScopePart) (source : String) : Guard :=
  if a.reference != reference then fact source "Nachweis betrifft ein anderes Konto, Darlehen oder andere Parteien" .unknown
  else match a with
  | .granted grant => grant.scope atTime part source
  | .section505 corresponding => corresponding.scope atTime part source

structure StatementCycle where
  reference : AccountRef
  cycle : String
  startsAt : Moment
  throughTime : Moment
  legallyMonthlyRegular : Evidence := .unknown
  deriving Repr

def StatementCycle.scope (c : StatementCycle) (a : Arrangement) : Guard :=
  if c.reference != a.reference then fact statementSource "Der Abrechnungszeitraum ist diesem Konto nicht zugeordnet" .unknown
  else .all [
    a.scope c.throughTime .accountInformation statementSource,
    .check "Bezeichneter regelmäßiger Zeitraum beginnt spätestens an seinem Ende"
      (!c.cycle.isEmpty && c.startsAt.noLaterThan c.throughTime),
    fact statementSource "Dieser rechtlich zugeordnete regelmäßige Informationszeitpunkt wahrt die Mindestfrequenz einmal im Monat"
      c.legallyMonthlyRegular]

structure AccountStatementFields where
  exactPeriod : Evidence := .unknown
  disbursementDatesAndAmounts : Evidence := .unknown
  previousStatementDateAndBalance : Evidence := .unknown
  newBalance : Evidence := .unknown
  repaymentDatesAndAmounts : Evidence := .unknown
  appliedBorrowingRate : Evidence := .unknown
  costsCharged : Evidence := .unknown
  minimumRepaymentApplicable : Evidence := .unknown
  minimumRepaymentProvided : Evidence := .unknown
  deriving Repr

def AccountStatementFields.complete (fields : AccountStatementFields) : Guard := .all [
  fact statementSource "Nr. 1. Genauer Zeitraum ist angegeben" fields.exactPeriod,
  fact statementSource "Nr. 2. Auszahlungen mit Datum und Höhe sind angegeben" fields.disbursementDatesAndAmounts,
  fact statementSource "Nr. 3. Saldo und Datum der vorherigen Unterrichtung sind angegeben" fields.previousStatementDateAndBalance,
  fact statementSource "Nr. 4. Neuer Saldo ist angegeben" fields.newBalance,
  fact statementSource "Nr. 5. Rückzahlungen mit Datum und Höhe sind angegeben" fields.repaymentDatesAndAmounts,
  fact statementSource "Nr. 6. Angewendeter Sollzinssatz ist angegeben" fields.appliedBorrowingRate,
  fact statementSource "Nr. 7. Erhobene Kosten sind angegeben" fields.costsCharged,
  .any [.deny (fact statementSource "Nr. 8. Es ist ein Mindestbetrag zurückzuzahlen" fields.minimumRepaymentApplicable),
    fact statementSource "Nr. 8. Der einschlägige zurückzuzahlende Mindestbetrag ist angegeben" fields.minimumRepaymentProvided]]

structure Statement where
  reference : AccountRef
  cycle : String
  delivery : LaterNotice
  fields : AccountStatementFields
  timelyForCycle : Evidence := .unknown
  deriving Repr

def Statement.satisfied (s : Statement) (a : Arrangement) (c : StatementCycle) : Guard :=
  if s.reference != c.reference || s.cycle != c.cycle then
    fact statementSource "Unterrichtung ist diesem Konto und diesem Informationszeitraum nicht zugeordnet" .unknown
  else .all [
    c.scope a,
    (match s.delivery.kind with
     | .overdraftStatement504One => .top
     | .unknown => fact statementSource "Mitteilungsart ist offen" .unknown
     | .disputed => fact statementSource "Mitteilungsart ist widersprüchlich" .disputed
     | _ => .bottom),
    (ConsumerLoanFormAndContent.postContractMediumSatisfiedRule a.loan s.delivery).guard,
    (match s.delivery.communication.received.when? with
    | some received => .check "Mitteilung geht im zugeordneten Zeitraum zu"
        (c.startsAt.noLaterThan received && received.noLaterThan c.throughTime)
    | none => fact statementSource "Zeitpunkt des Zugangs innerhalb des Informationszeitraums ist offen" .unknown),
    fact statementSource "Konkreter Zugang bedient diese regelmäßige Informationspflicht rechtzeitig" s.timelyForCycle,
    s.fields.complete]

inductive ChangeKind where
  | borrowingRate | agreedCost (position : String)
  deriving BEq, Repr

structure Increase where
  reference : AccountRef
  adjustment : RateAdjustment
  kind : ChangeKind
  old : Int
  new : Int
  comparedSamePositionAndUnit : Evidence := .unknown
  changeOfAgreedCost : Evidence := .unknown
  deriving Repr

def Increase.requiresInformation (i : Increase) (a : Arrangement) (kind : ChangeKind) : Guard :=
  let source := match kind with | .borrowingRate => rateSource | .agreedCost _ => costsSource
  if i.reference != a.reference || i.adjustment.reference != a.reference.loan then
    fact source "Anpassung betrifft ein anderes Konto oder Darlehen" .unknown
  else .all [
    .check "Geprüfte konkrete Preisposition und Änderungsart sind dieselben"
      (!i.adjustment.id.isEmpty && i.kind == kind),
    i.adjustment.evaluatedAdjustment.seen a.loan.context.asOf "Beurteilte Zins- oder Kostenänderung" [source],
    (match i.adjustment.evaluatedAdjustment.when? with
    | some t => a.scope t .accountInformation source
    | none => fact source "Auswertungszeitpunkt der Anpassung ist offen" .unknown),
    fact source "Alter und neuer Wert vergleichen dieselbe Vertragsposition in derselben Einheit" i.comparedSamePositionAndUnit,
    (if i.comparedSamePositionAndUnit == .yes then .check "Geprüfte Vertragsposition wird tatsächlich erhöht" (i.old < i.new)
     else .top),
    match kind with
    | .borrowingRate => fact source "Anpassung betrifft veränderlichen Sollzinssatz der bezeichneten Vereinbarung"
        i.adjustment.variableRateClauseForThisChange
    | .agreedCost position => .all [.check "Die vereinbarte sonstige Kostenposition ist bezeichnet" !position.isEmpty,
        fact source "Geprüfter Betrag betrifft vereinbarte sonstige Kosten" i.changeOfAgreedCost]]

inductive RateDeviation where
  | reference (proof : ReferenceDeviation)
  | auction (proof : AuctionDeviation)
  deriving Repr

def Increase.disclosedRate (i : Increase) (a : Arrangement) (n : AdjustmentNotice)
    (exception : Assessment RateDeviation) : Guard :=
  let special := exception.guard rateSource "Wirksame abweichende §-493-Unterrichtung" (fun route =>
    match route with
    | .reference d => d.guard i.adjustment n.documents a.loan
    | .auction d => d.guard i.adjustment n.documents a.loan)
  .all [i.requiresInformation a .borrowingRate, .any [n.rule i.adjustment a.loan, special]]

structure CostNotice where
  reference : AccountRef
  affectedAdjustment : String
  delivery : LaterNotice
  includesAdjustedCostAndConsequences : Evidence := .unknown
  satisfiesCorrespondingArt247Requirements : Evidence := .unknown
  legallyPriorAtSharedTime : Evidence := .unknown
  deriving Repr

def CostNotice.disclosed (n : CostNotice) (i : Increase) (a : Arrangement) (position : String) : Guard :=
  if n.reference != i.reference || n.affectedAdjustment != i.adjustment.id then
    fact costsSource "Kostenmitteilung betrifft nicht die genau geprüfte Änderung" .unknown
  else .all [i.requiresInformation a (.agreedCost position),
    (match n.delivery.kind with
    | .overdraftIncrease504Three => .top
    | _ => fact costsSource "Zuordnung der Mitteilung zum Kostenanstieg bleibt offen" .unknown),
    (ConsumerLoanFormAndContent.postContractMediumSatisfiedRule a.loan n.delivery).guard,
    (match n.delivery.communication.received.when?, i.adjustment.evaluatedAdjustment.when? with
    | some received, some atTime => precedes received atTime costsSource
        "Mitteilung liegt vor dem untersuchten Wirksamkeitszeitpunkt" n.legallyPriorAtSharedTime
    | _, _ => fact costsSource "Zeitliche Reihenfolge von Mitteilung und Wirksamkeit bleibt offen" .unknown),
    fact costsSource "Mitteilung bezeichnet die Erhöhung der genau vereinbarten Kostenposition und ihre Folgen"
      n.includesAdjustedCostAndConsequences,
    fact costsSource "Die nach Art. 247 § 15 EGBGB entsprechend beurteilten erforderlichen Inhalte sind angegeben"
      n.satisfiesCorrespondingArt247Requirements]

inductive CancellationKind where
  | full | reduction (remainingLimit : Nat)
  deriving BEq, Repr

structure Cancellation where
  reference : AccountRef
  id : String
  issuedBy : String
  recipient : String
  kind : CancellationKind
  terminated : Observation
  effectiveAt : Moment
  contractualCancellationValidlyDeclared : Evidence := .unknown
  legallyRelevantEffectiveTime : Evidence := .unknown
  deriving Repr

def Cancellation.scope (c : Cancellation) (a : Application) : Guard := .all [
  .check "Die konkrete Kündigung oder Teilkündigung bezeichnet dieselben Parteien"
    (!c.id.isEmpty && c.issuedBy == c.reference.loan.lender && c.recipient == c.reference.loan.borrower),
  c.terminated.seen a.asOf "Kündigung oder Teilkündigung wurde tatsächlich erklärt" [cancellationSource],
  (match c.terminated.when? with
  | some t => .all [
      a.scope c.reference t .termination cancellationSource,
      if c.legallyRelevantEffectiveTime == .yes && !t.noLaterThan c.effectiveAt then
        fact cancellationSource "Belegter Wirksamkeitszeitpunkt liegt vor der belegten Kündigungserklärung" .disputed
      else .top]
  | none => fact cancellationSource "Zeitpunkt der zugeordneten Kündigungserklärung ist offen" .unknown),
  fact cancellationSource "Gerade die bezeichnete Kündigung oder Teilkündigung ist als solche rechtlich zugeordnet"
    c.contractualCancellationValidlyDeclared,
  (match a, c.kind with
   | .granted terms, .reduction remaining => .check "Die verbleibende eingeräumte Grenze ist niedriger"
       (remaining < terms.limit)
   | _, _ => .top)]

inductive AdditionalNoticeForm where
  | noneRequired (verified : Evidence)
  | required (basis : String) (appliesToThisNotice satisfied : Evidence)
  | unknown | disputed
  deriving Repr

def AdditionalNoticeForm.valid : AdditionalNoticeForm → Guard
  | .noneRequired verified => fact cancellationSource
      "Weitere Formanforderungen wurden für diese konkrete Mitteilung rechtlich ausgeschlossen" verified
  | .required basis applies satisfied =>
    if basis.isEmpty || applies != .yes then
      fact cancellationSource "Eigenständige weitere Formanforderung ist dieser Mitteilung rechtlich nicht sicher zugeordnet"
        (if applies == .disputed then .disputed else .unknown)
    else fact cancellationSource s!"Die weitere konkret einschlägige Formanforderung ist erfüllt. Rechtsgrund {basis}" satisfied
  | .unknown => fact cancellationSource "Eigenständige weitere Formanforderungen an die konkrete Mitteilung bleiben offen" .unknown
  | .disputed => fact cancellationSource "Eigenständige weitere Formanforderungen sind widersprüchlich beurteilt" .disputed

structure CancellationNotice where
  reference : AccountRef
  cancellation : String
  recipient : String
  issuer : String
  received : Observation
  medium : Medium
  communicatedInAgreedWay : Evidence := .unknown
  describesTerminationOrReduction : Evidence := .unknown
  legallyAfterDeclarationAtSharedTime : Evidence := .unknown
  actualBoundaryMeetsFullLead : Evidence := .unknown
  additionalForm : AdditionalNoticeForm := .unknown
  section492ForLegacyTermination : Evidence := .unknown
  deriving Repr

def calendarLead (first last : Deadlines.Date) : Int :=
  last.toDaysSinceUNIXEpoch.val - first.toDaysSinceUNIXEpoch.val

def CancellationNotice.section492Applies (n : CancellationNotice) (a : Application) : Guard :=
  let source := ConsumerLoanFormAndContent.durableSource
  if n.reference != a.reference then fact source "Formbeurteilung für die Mitteilung zu genau diesem Konto bleibt offen" .unknown
  else match a with
    | .section505 _ => fact source "§ 505 Abs. 4 Satz 1 schließt § 492 Abs. 1 bis 7 für diesen geprüften Fall des § 505 Abs. 1 aus" .no
    | .granted terms =>
      let c := terms.loan.context
      if c.relevantTimeEstablished == .yes && !ConsumerLoanScope.reformCutoff.noLaterThan c.atTime then
        fact source "§ 492 Abs. 5 Satz 1 ist nach gesonderter Prüfung des Art. 229 § 71 EGBGB auf diese Kündigungsmitteilung anwendbar"
          n.section492ForLegacyTermination
      else .all [
        terms.loan.withinScope (.form .durableMedium),
        fact source "Die geprüfte Mitteilung ist eine nach Vertragsabschluss abzugebende Erklärung des Darlehensgebers" .yes]

def CancellationNotice.formSatisfied (n : CancellationNotice) (a : Application) : Guard := .all [
  .any [.deny (n.section492Applies a), n.medium.durable ConsumerLoanFormAndContent.durableSource],
  n.additionalForm.valid]

def CancellationNotice.timely (n : CancellationNotice) (c : Cancellation) (a : Application) : Guard :=
  if n.reference != c.reference || n.cancellation != c.id then
    fact cancellationSource "Informationsakte ist nicht der genau geprüften Kündigung oder Teilkündigung zugeordnet" .unknown
  else .all [
    c.scope a,
    .check "Mitteilung stammt vom zuständigen Darlehensgeber an denselben Darlehensnehmer"
      (n.issuer == c.issuedBy && n.recipient == c.recipient),
    n.received.seen a.asOf "Konkrete Mitteilung über Beendigung oder Kürzung ist zugegangen" [cancellationSource],
    n.formSatisfied a,
    fact cancellationSource "Mitteilung benutzt die vereinbarte Weise" n.communicatedInAgreedWay,
    fact cancellationSource "Mitteilung erklärt die aus genau dieser Kündigung folgende Beendigung oder Kürzung"
      n.describesTerminationOrReduction,
    match c.terminated.when?, n.received.when? with
    | some issued, some received =>
      let days := calendarLead received.day c.effectiveAt.day
      .all [
        precedes issued received cancellationSource "Mitteilung erfolgt nach der Kündigungserklärung"
          n.legallyAfterDeclarationAtSharedTime,
        if c.legallyRelevantEffectiveTime != .yes then
          fact cancellationSource "Wirksamkeitszeitpunkt für den gesetzlichen Vorlauf"
            (if c.legallyRelevantEffectiveTime == .disputed then .disputed else .unknown)
        else if days == 30 then
          fact cancellationSource "Am genau dreißigsten Kalendertag ist die rechtlich volle Vorlaufzeit bezeugt"
            n.actualBoundaryMeetsFullLead
        else .check "Mitteilung hat mehr als dreißig bzw. weniger als dreißig Kalendertage Vorlauf"
          (30 < days)]
    | _, _ => fact cancellationSource "Zeitpunkte der zugeordneten Erklärung und Mitteilung sind nicht beide festgestellt" .unknown]

structure DrawnAmount where
  reference : AccountRef
  cancellation : String
  measured : Observation
  drawn : Nat
  amountInTerminatedPortion : Nat
  unit : String
  actualUseOfCancelledFacility : Evidence := .unknown
  amountOfLegallyAffectedUseDetermined : Evidence := .unknown
  usedBeforeEndingAtSharedTime : Evidence := .unknown
  deriving Repr

def DrawnAmount.inScope (d : DrawnAmount) (c : Cancellation) (a : Application) : Guard :=
  if d.reference != c.reference || d.cancellation != c.id then
    fact repaymentSource "Inanspruchnahme ist nicht der konkreten gekündigten Überziehung zugeordnet" .unknown
  else .all [
    c.scope a,
    .check "Tatsächlich in Anspruch genommener, von der Kündigung erfasster Betrag ist positiv und hinreichend bezeichnet"
      (!d.unit.isEmpty && 0 < d.amountInTerminatedPortion && d.amountInTerminatedPortion ≤ d.drawn),
    d.measured.seen a.asOf "Inanspruchnahme des gekündigten Teils ist tatsächlich belegt" [repaymentSource],
    (match d.measured.when? with
     | some measured =>
       if c.legallyRelevantEffectiveTime == .yes then precedes measured c.effectiveAt repaymentSource
         "Inanspruchnahme liegt vor Beendigung oder Kürzung" d.usedBeforeEndingAtSharedTime
       else fact repaymentSource "Zeitbezug zur Beendigung oder Kürzung ist offen" .unknown
     | none => fact repaymentSource "Inanspruchnahmezeit ist offen" .unknown),
    fact repaymentSource "Eben diese gekündigte Überziehungsmöglichkeit wurde vorher tatsächlich benutzt"
      d.actualUseOfCancelledFacility,
    fact repaymentSource "Der beurteilte Betrag betrifft nur die rechtswirksam erklärte Kündigung oder Teilkündigung"
      d.amountOfLegallyAffectedUseDetermined,
    (match a, c.kind with
    | .granted terms, .full => .check "Dieselbe Rechnungseinheit und der gesamte bezogene eingeräumte Betrag sind erfasst"
        (d.unit == terms.unit && d.drawn ≤ terms.limit && d.amountInTerminatedPortion == d.drawn)
    | .granted terms, .reduction remaining =>
      .check "Es ist genau der genutzte Betrag erfasst, der nach der Kürzung die neue Grenze überschreitet"
        (d.unit == terms.unit && d.drawn ≤ terms.limit && d.amountInTerminatedPortion == d.drawn - remaining)
    | .section505 _, _ => .top)]

structure EarlierRepaymentChoice where
  reference : AccountRef
  cancellation : String
  borrower : String
  made : Observation
  reallyPrefersEarlierRepayment : Evidence := .unknown
  deriving Repr

def EarlierRepaymentChoice.check (e : EarlierRepaymentChoice) (c : Cancellation) (atTime : Moment) : Guard :=
  if e.reference != c.reference || e.cancellation != c.id || e.borrower != c.recipient then
    fact earlySource "Frühere Rückzahlungsentscheidung betrifft andere Parteien oder eine andere Kündigung" .unknown
  else .all [
    e.made.seen atTime "Darlehensnehmer hat sich zu diesem Zeitpunkt selbst für frühere Rückzahlung entschieden" [earlySource],
    fact earlySource "Erklärung betrifft rechtlich die frühere Zahlung des gerade gekündigten Teilbetrags"
      e.reallyPrefersEarlierRepayment]

structure Enforcement where
  reference : AccountRef
  cancellation : String
  docket : String
  initiation : Observation
  forCollectionOfCancelledPart : Evidence := .unknown
  deriving Repr

structure RepaymentOffer where
  reference : AccountRef
  cancellation : String
  issuer : String
  recipient : String
  received : Observation
  amount : Nat
  unit : String
  termCount : Nat
  equalMonthlyTerms : Evidence := .unknown
  noAdditionalCost : Evidence := .unknown
  borrowingRateMatchesFacility : Evidence := .unknown
  beforeAtSharedTime : Evidence := .unknown
  afterCancellationAtSharedTime : Evidence := .unknown
  afterRelevantUseAtSharedTime : Evidence := .unknown
  deriving Repr

def RepaymentOffer.complies (o : RepaymentOffer) (c : Cancellation) (a : Application)
    (d : DrawnAmount) (enforcement : Assessment Enforcement) : Guard :=
  if o.reference != c.reference || o.cancellation != c.id then
    fact repaymentSource "Konkretes Ratenangebot betrifft eine andere Kündigung oder ein anderes Darlehen" .unknown
  else .all [
    d.inScope c a,
    .check "Ratenangebot ist von diesem Darlehensgeber an genau denselben Darlehensnehmer gerichtet"
      (o.issuer == c.issuedBy && o.recipient == c.recipient),
    o.received.seen a.asOf "Rückzahlung in Raten wurde dem Darlehensnehmer tatsächlich angeboten" [repaymentSource],
    .check "Angebot erfasst exakt den im Umfang der Kündigung in Anspruch genommenen Betrag in zwölf Raten"
      (o.amount == d.amountInTerminatedPortion && o.unit == d.unit && o.termCount == 12),
    fact repaymentSource "Die zwölf Raten sind gleich und monatlich" o.equalMonthlyTerms,
    fact repaymentSource "Für dieses Ratenangebot fallen keine zusätzlichen Kosten an" o.noAdditionalCost,
    fact repaymentSource "Angebot gilt zum Sollzinssatz genau der betroffenen Überziehungsmöglichkeit" o.borrowingRateMatchesFacility,
    (match c.terminated.when?, d.measured.when?, o.received.when? with
    | some issued, some used, some offered => .all [
        precedes issued offered repaymentSource "Ratenangebot betrifft die zeitlich zugeordnete Kündigung"
          o.afterCancellationAtSharedTime,
        precedes used offered repaymentSource "Ratenangebot erfasst die zeitlich zugeordnete tatsächliche Inanspruchnahme"
          o.afterRelevantUseAtSharedTime]
    | _, _, _ => fact repaymentSource "Reihenfolge von Kündigung, Benutzung und Ratenangebot bleibt offen" .unknown),
    match enforcement, o.received.when? with
    | .absent .yes, some _ => .top
    | .recorded e, some offered =>
      if e.reference != c.reference || e.cancellation != c.id then
        fact repaymentSource "Vollstreckungsakte betrifft ein anderes Darlehen oder eine andere Kündigung" .unknown
      else .all [
        .check "Einschlägiges Vollstreckungsverfahren ist bezeichnet" !e.docket.isEmpty,
        fact repaymentSource "Verfahren dient der Durchsetzung genau des gekündigten Teilbetrags" e.forCollectionOfCancelledPart,
        match e.initiation with
        | .occurred initiated => precedes offered initiated repaymentSource
            "Angebot geht vor der zugeordneten Einleitung der Zwangsvollstreckung zu" o.beforeAtSharedTime
        | .absent => .top
        | .unknown => fact repaymentSource "Ob vor dem Angebot eingeleitet wurde, bleibt offen" .unknown
        | .disputed => fact repaymentSource "Einleitung der zugeordneten Zwangsvollstreckung ist streitig" .disputed]
    | .disputed, _ => fact repaymentSource "Akte des Vollstreckungsverfahrens ist widersprüchlich" .disputed
    | _, _ => fact repaymentSource "Geschlossene Negativakte oder bezeugte Einleitungszeit zur Zwangsvollstreckung fehlt" .unknown]

structure TerminationFacts where
  application : Application
  cancellation : Cancellation
  notice : Assessment CancellationNotice := .unknown
  draw : Assessment DrawnAmount := .unknown
  earlierChoice : Assessment EarlierRepaymentChoice := .unknown
  repaymentOffer : Assessment RepaymentOffer := .unknown
  enforcement : Assessment Enforcement := .unknown
  deriving Repr

def TerminationFacts.noticeDuty (f : TerminationFacts) : Guard :=
  f.cancellation.scope f.application

def TerminationFacts.noticeSatisfied (f : TerminationFacts) : Guard :=
  f.notice.guard cancellationSource "Vollständige Mitteilung zu dieser Kündigung oder Teilkündigung"
    (·.timely f.cancellation f.application)

def TerminationFacts.earlierChoiceFor (f : TerminationFacts) (atTime : Moment) : Guard :=
  f.earlierChoice.guard earlySource "Eigene frühere Rückzahlungsentscheidung"
    (·.check f.cancellation atTime)

def TerminationFacts.offerDutyCutoff (f : TerminationFacts) : Moment :=
  let horizon := f.application.asOf
  match f.enforcement with
  | .recorded e =>
    if e.reference == f.cancellation.reference && e.cancellation == f.cancellation.id &&
      !e.docket.isEmpty && e.forCollectionOfCancelledPart == .yes then
      match e.initiation.when? with
      | some initiated => if initiated.noLaterThan horizon then initiated else horizon
      | none => horizon
    else horizon
  | _ => horizon

def TerminationFacts.repaymentOfferDuty (f : TerminationFacts) : Guard := .all [
  f.noticeDuty,
  f.draw.guard repaymentSource "Genau die gekündigte Möglichkeit wurde mit im Umfang erfasstem Betrag genutzt"
    (·.inScope f.cancellation f.application),
  .deny (f.earlierChoiceFor f.offerDutyCutoff)]

def TerminationFacts.repaymentOfferSatisfied (f : TerminationFacts) : Guard :=
  f.draw.guard repaymentSource "Vorherige Nutzung des von der Kündigung erfassten Darlehensteils" (fun d =>
    f.repaymentOffer.guard repaymentSource "Konkretes früheres Rückzahlungsangebot"
      (·.complies f.cancellation f.application d f.enforcement))

def compensationExcluded (a : Arrangement) (atTime : Moment) : Guard :=
  a.scope atTime .accountInformation compensationSource

private def finding (id text : String) (reference : AccountRef) (sources : List String)
    (guard : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨"overdraft-" ++ id, sources, reference.subject, text, guard, if guard.established then atTime else none⟩

def statementRules (a : Arrangement) (c : StatementCycle) (s : Assessment Statement := .unknown) : List (Branch String) :=
  [finding "at-least-monthly-duty"
      "Der Darlehensgeber muss über die Angaben des Art. 247 § 16 EGBGB regelmäßig und mindestens einmal im Monat unterrichten."
      a.reference [statementSource] (a.scope c.throughTime .accountInformation statementSource) c.throughTime.tick?,
   finding "identified-monthly-cycle"
      "Der zugeordnete Zeitraum erfüllt nach dem rechtlichen Zeitbefund die Mindestfrequenz der Kontoauszüge."
      a.reference [statementSource] (c.scope a) c.throughTime.tick?,
   finding "statement-given-with-required-content"
      "Konkrete Unterrichtung, rechtzeitiger Zugang, Datenträger und die bezeugten Pflichtangaben erfüllen den geprüften Zeitraum."
      a.reference [statementSource] (s.guard statementSource "Vollständige Unterrichtung in diesem Zeitraum" (·.satisfied a c)),
   finding "compensation-excluded"
      "Ein Anspruch auf Vorfälligkeitsentschädigung nach § 502 ist für die eingeräumte Überziehungsmöglichkeit ausgeschlossen."
      a.reference [compensationSource] (compensationExcluded a c.throughTime) c.throughTime.tick?]

def increaseRules (a : Arrangement) (i : Increase) (rateNotice : Assessment AdjustmentNotice := .unknown)
    (costNotice : Assessment CostNotice := .unknown) (deviation : Assessment RateDeviation := .unknown) :
    List (Branch String) :=
  let atTime := i.adjustment.evaluatedAdjustment.when?.bind Moment.tick?
  match i.kind with
  | .borrowingRate =>
    [finding "solicited-rate-increase-prior-notice"
      "Für die konkret erhöhte Sollzinsposition gilt § 493 Abs. 3. Der Wirksamkeitszeitpunkt wird unter dessen Voraussetzungen geprüft."
      a.reference [rateSource] (i.requiresInformation a .borrowingRate) atTime,
     finding "rate-increase-notice-or-deviation-established"
      "Die Unterrichtung für diesen Zeitpunkt erfüllt den §-493-Regelweg oder eine nachgewiesene wirksame Abweichung."
      a.reference [rateSource]
      (rateNotice.guard rateSource "Beurteilung der Mitteilung über den erhöhten Sollzinssatz" (i.disclosedRate a · deviation)) atTime]
  | .agreedCost position =>
    [finding "increased-agreed-costs-corresponding-notice"
      "Für die erhöhte vereinbarte sonstige Kostenposition wird § 493 Abs. 3 entsprechend angewendet."
      a.reference [costsSource] (i.requiresInformation a (.agreedCost position)) atTime,
     finding "cost-increase-notice-established"
      "Die Unterrichtung erfüllt für die konkrete Erhöhung die entsprechend beurteilte Mitteilungspflicht."
      a.reference [costsSource] (costNotice.guard costsSource "Beachtliche Unterrichtung über die erhöhten Kosten"
        (·.disclosed i a position)) atTime]

def TerminationFacts.rules (f : TerminationFacts) : List (Branch String) :=
  let c := f.cancellation
  let outcome := match c.kind with
    | .full => "Beendigung der Überziehungsmöglichkeit"
    | .reduction limit => s!"Kürzung der Überziehungsmöglichkeit auf die angegebene Grenze {limit}"
  [finding "notice-duty-after-termination"
      s!"Der Darlehensgeber muss nach Kündigung in der vereinbarten Weise mit mindestens dreißig Tagen Vorlauf über die {outcome} informieren."
      c.reference [cancellationSource] f.noticeDuty (c.terminated.when?.bind Moment.tick?),
   finding "notice-meets-thirty-day-lead"
      "Die zugeordnete Kündigungsmitteilung ging in der vereinbarten Weise mit dem erforderlichen Vorlauf zu."
      c.reference [cancellationSource] f.noticeSatisfied c.effectiveAt.tick?,
   finding "duty-to-offer-twelve-instalments"
      "Für den konkreten genutzten und gekündigten Teil ist vor Einleitung der Zwangsvollstreckung die Rückzahlung in zwölf gleichen Monatsraten ohne Zusatzkosten zum geltenden Sollzinssatz anzubieten."
      c.reference [repaymentSource, earlySource] f.repaymentOfferDuty,
   finding "repayment-offer-met"
      "Die konkret erforderliche Ratenzahlung ist dem Darlehensnehmer in der bezeugten zeitlichen Lage tatsächlich angeboten."
      c.reference [repaymentSource] f.repaymentOfferSatisfied,
   finding "borrower-elected-earlier-repayment"
      "Der Darlehensnehmer entschied sich im maßgeblichen Zeitraum selbst für frühere Rückzahlung."
      c.reference [earlySource] (.all [f.noticeDuty, f.earlierChoiceFor f.offerDutyCutoff])]

namespace Examples

def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

def day (d : Std.Time.Day.Ordinal) : Moment := dated 2027 1 d
def january (d : Std.Time.Day.Ordinal) : Observation := .occurred (day d)
def concluded := dated 2026 12 5
def evaluated := dated 2027 3 15

def ref : AccountRef := ⟨⟨"Eingeräumte Kontoüberziehung O504", "Bank O", "Leif"⟩, "Girokonto G"⟩

def ctx : ConsumerLoanScope.Context :=
  ⟨ref.loan, concluded, evaluated, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩

def credit : ConsumerLoanScope.Facts :=
  ⟨ctx, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
    ⟨none, .yes⟩, .absent .yes⟩

def overdraft : Arrangement := ⟨ref, credit, .occurred concluded, .yes, .yes, 1000, "EUR", .unknown⟩

def communication (label : String) (received : Observation) : ConsumerLoanContractForm.LoanCommunication :=
  ⟨ref.loan, label, ref.loan.lender, ref.loan.borrower, received, .yes⟩

def cycle : StatementCycle := ⟨ref, "Monatszeitraum M1", day 1, day 31, .yes⟩

def statementMedium : LaterNotice :=
  ⟨communication "Kontoauszug Januar" (january 31), .overdraftStatement504One, .current, .paper, .no, .yes, .unknown⟩

def statement : Statement :=
  ⟨ref, cycle.cycle, statementMedium, ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes, .no, .no⟩, .yes⟩

def increase : Increase :=
  ⟨ref, ⟨ref.loan, "Sollzinserhöhung Z", january 24, .yes⟩, .borrowingRate, 300, 400, .yes, .unknown⟩

def rateAdvice : AdjustmentNotice :=
  ⟨⟨communication "Zinsunterrichtung" (january 22), .rateAdjustment493Three, .current, .paper, .no, .yes, .unknown⟩,
    increase.adjustment.id, .yes, .yes, .yes, .no, .no, .unknown⟩

def costIncrease : Increase :=
  {increase with
    kind := .agreedCost "Bezeichnete Kosten C"
    adjustment := {increase.adjustment with id := "Kostenerhöhung C"}
    changeOfAgreedCost := .yes}

def costAdvice : CostNotice :=
  ⟨ref, costIncrease.adjustment.id,
    ⟨communication "Kostenunterrichtung" (january 23), .overdraftIncrease504Three, .current, .paper, .no, .yes, .unknown⟩,
    .yes, .yes, .unknown⟩

def cancellation : Cancellation :=
  ⟨ref, "Teilkuendigung K1", ref.loan.lender, ref.loan.borrower, .reduction 600,
    january 1, dated 2027 2 1, .yes, .yes⟩

def cancellationNotice : CancellationNotice :=
  ⟨ref, cancellation.id, ref.loan.borrower, ref.loan.lender, january 2, .paper,
    .yes, .yes, .unknown, .yes, .noneRequired .yes, .unknown⟩

def draw : DrawnAmount :=
  ⟨ref, cancellation.id, january 15, 780, 180, "EUR", .yes, .yes, .unknown⟩

def repayment : RepaymentOffer where
  reference := ref
  cancellation := cancellation.id
  issuer := ref.loan.lender
  recipient := ref.loan.borrower
  received := january 21
  amount := 180
  unit := "EUR"
  termCount := 12
  equalMonthlyTerms := .yes
  noAdditionalCost := .yes
  borrowingRateMatchesFacility := .yes

def enforcement : Enforcement := ⟨ref, cancellation.id, "Verfahren V", .occurred (dated 2027 2 12), .yes⟩

def plan : TerminationFacts :=
  ⟨.granted overdraft, cancellation, .recorded cancellationNotice, .recorded draw, .absent .yes,
    .recorded repayment, .recorded enforcement⟩

def earlyChoice : EarlierRepaymentChoice :=
  ⟨ref, cancellation.id, ref.loan.borrower, .occurred (dated 2027 2 2), .yes⟩

def asOlder (status : Evidence) : Arrangement :=
  let prior := dated 2026 11 17
  let priorCredit := {credit with context := {ctx with atTime := prior}}
  {overdraft with
    loan := priorCredit
    granted := .occurred prior
    legacy := .recorded ⟨⟨ref.loan, .yes⟩, status, .yes⟩}

def otherAccount : AccountRef := {ref with account := "Fremdes Konto"}

def corresponding : CorrespondingScope :=
  ⟨ref, .occurred concluded, evaluated, ConsumerLoanScope.reformCutoff, .yes, .yes, .unknown⟩

def noticeWithUnprovenDurability : CancellationNotice :=
  {cancellationNotice with medium := .unknown}

def noticeWithNonDurableMedium : CancellationNotice :=
  {cancellationNotice with medium := .other "Vereinbarter nicht dauerhafter Kanal" {declarationOnMedium := .no}}

def noticeWithExplicitFormFailure : CancellationNotice :=
  {noticeWithUnprovenDurability with
    additionalForm := .required "Gesondert wirksam vereinbarte Dokumentenform" .yes .no}

def directNoticeWithoutDurability : TerminationFacts :=
  {plan with notice := .recorded noticeWithUnprovenDurability}

def correspondingNoticeWithoutDurability : TerminationFacts :=
  {directNoticeWithoutDurability with application := .section505 corresponding}

def recordedInCourt : Arrangement :=
  let document : ConsumerLoanScope.CourtFile :=
    ⟨ref.loan, "Vollständiges gerichtliches Protokoll", .occurred concluded, .recordedProtocol .yes .yes, .yes, .yes, .yes⟩
  {overdraft with loan := {credit with court := ⟨some document, .yes⟩}}

def openGuard (g : Guard) : Bool := !g.established && !(g.established false)

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem actualFacilityAndTransitionNeedExactOriginalGrant :
  (overdraft.scope (day 20) .accountInformation statementSource).established ∧
  (compensationExcluded overdraft (day 25)).established ∧
  ((asOlder .yes).scope (day 20) .termination cancellationSource).established ∧
  ((asOlder .no).scope (day 20) .termination cancellationSource).established false ∧
  openGuard ((asOlder .unknown).scope (day 20) .termination cancellationSource) ∧
  (Guard.gaps (({overdraft with granted := .occurred (day 2)}).grantAnchor (day 20) statementSource)).any
    (fun (p : Premise) => p.evidence == Evidence.disputed) := by decide

theorem correctMonthlyStatementUsesAllApplicableItems :
  (statement.satisfied overdraft cycle).established ∧
  (({statement with fields := {statement.fields with costsCharged := .no}}).satisfied overdraft cycle).established false ∧
  (({statement with fields := {statement.fields with minimumRepaymentApplicable := .yes}}).satisfied overdraft cycle).established false ∧
  openGuard (({statement with fields := {statement.fields with minimumRepaymentApplicable := .unknown}}).satisfied overdraft cycle) ∧
  openGuard (({statement with reference := otherAccount}).satisfied overdraft cycle) := by decide

theorem rateAndAgreedCostsAreDistinctAndRequireAnIncrease :
  (increase.disclosedRate overdraft rateAdvice (.absent .yes)).established ∧
  (({increase with new := 300}).requiresInformation overdraft .borrowingRate).established false ∧
  (({increase with new := 250}).requiresInformation overdraft .borrowingRate).established false ∧
  (costAdvice.disclosed costIncrease overdraft "Bezeichnete Kosten C").established ∧
  (({costIncrease with changeOfAgreedCost := .no}).requiresInformation overdraft (.agreedCost "Bezeichnete Kosten C")).established false ∧
  openGuard (({costAdvice with affectedAdjustment := increase.adjustment.id}).disclosed costIncrease overdraft "Bezeichnete Kosten C") := by decide

theorem thirtyDaysAndSameCancellationAreNeeded :
  plan.noticeDuty.established ∧ plan.noticeSatisfied.established ∧
  ({plan with notice := .recorded {cancellationNotice with received := january 3}}).noticeSatisfied.established false ∧
  openGuard ({plan with notice := .recorded {cancellationNotice with actualBoundaryMeetsFullLead := .unknown}}).noticeSatisfied ∧
  openGuard ({plan with notice := .recorded {cancellationNotice with cancellation := "Andere Kündigung"}}).noticeSatisfied ∧
  ({plan with notice := .recorded {cancellationNotice with communicatedInAgreedWay := .no}}).noticeSatisfied.established false := by decide

private def unknownEffectiveDate := {plan with
  cancellation := {cancellation with legallyRelevantEffectiveTime := .unknown}}

private def immediateEffect := {plan with
  cancellation := {cancellation with effectiveAt := day 1}}

theorem dutyArisesWithTheCancellationAndComplianceUsesItsEffectiveDate :
  unknownEffectiveDate.noticeDuty.established ∧ openGuard unknownEffectiveDate.noticeSatisfied ∧
  immediateEffect.noticeDuty.established ∧ immediateEffect.noticeSatisfied.established false ∧
  openGuard ({plan with cancellation := {cancellation with effectiveAt := concluded}}).noticeDuty := by decide

theorem noticeFormKeepsStatutoryAndAgreedRequirementsSeparate :
  (noticeWithUnprovenDurability.section492Applies (.granted overdraft)).established ∧
  openGuard directNoticeWithoutDurability.noticeSatisfied ∧
  (noticeWithUnprovenDurability.section492Applies (.section505 corresponding)).established false ∧
  correspondingNoticeWithoutDurability.noticeSatisfied.established ∧
  ({plan with notice := .recorded noticeWithNonDurableMedium}).noticeSatisfied.established false ∧
  ({correspondingNoticeWithoutDurability with notice := .recorded noticeWithNonDurableMedium}).noticeSatisfied.established ∧
  ({directNoticeWithoutDurability with application := .granted recordedInCourt}).noticeSatisfied.established ∧
  openGuard (noticeWithUnprovenDurability.section492Applies (.granted (asOlder .yes))) ∧
  ({correspondingNoticeWithoutDurability with notice := .recorded {noticeWithUnprovenDurability with communicatedInAgreedWay := .no}}).noticeSatisfied.established false ∧
  ({correspondingNoticeWithoutDurability with notice := .recorded noticeWithExplicitFormFailure}).noticeSatisfied.established false ∧
  openGuard ({correspondingNoticeWithoutDurability with notice := .recorded {noticeWithUnprovenDurability with additionalForm := .unknown}}).noticeSatisfied := by decide

theorem repaymentTermsAndEarlierChoiceUseDifferentFacts :
  plan.repaymentOfferDuty.established ∧ plan.repaymentOfferSatisfied.established ∧
  ({plan with repaymentOffer := .recorded {repayment with noAdditionalCost := .no}}).repaymentOfferSatisfied.established false ∧
  ({plan with repaymentOffer := .recorded {repayment with termCount := 11}}).repaymentOfferSatisfied.established false ∧
  ({plan with repaymentOffer := .recorded {repayment with amount := 780}}).repaymentOfferSatisfied.established false ∧
  ({plan with draw := .recorded {draw with amountInTerminatedPortion := 179}}).repaymentOfferDuty.established false ∧
  ({plan with earlierChoice := .recorded earlyChoice}).repaymentOfferDuty.established false ∧
  ({plan with earlierChoice := .recorded {earlyChoice with made := .occurred (dated 2027 2 13)}}).repaymentOfferDuty.established := by decide

theorem correspondingTerminationHasItsOwnScope :
  ({plan with application := .section505 corresponding}).noticeDuty.established ∧
  ({plan with application := .section505 corresponding}).repaymentOfferSatisfied.established ∧
  openGuard ({plan with application := .section505 {corresponding with reference := otherAccount}}).noticeDuty ∧
  ({plan with application := .section505 {corresponding with legallyEligibleTermination := .no}}).noticeDuty.established false := by decide

private def demo (id text : String) (rules : List (Branch String)) : PackageCase :=
  ⟨"over-" ++ id, text, rules, evaluated.tick?, [], []⟩

def cases : List PackageCase := [
  demo "monthly-complete" "Das bezifferte Girokonto-Darlehen hat eine eingeräumte Überziehungsmöglichkeit. Der Monatsauszug auf Papier enthält alle erforderlichen Angaben."
    (statementRules overdraft cycle (.recorded statement)),
  demo "monthly-missing-costs" "Der sonst vollständige Kontoauszug lässt tatsächlich erhobene Kosten aus."
    (statementRules overdraft cycle (.recorded {statement with fields := {statement.fields with costsCharged := .no}})),
  demo "monthly-minimum-not-shown" "Ein zurückzuzahlender Mindestbetrag ist einschlägig. Der Auszug weist ihn nicht aus."
    (statementRules overdraft cycle (.recorded {statement with fields := {statement.fields with minimumRepaymentApplicable := .yes}})),
  demo "monthly-period-open" "Der konkrete Monatszeitraum ist bezeichnet. Seine rechtliche Einordnung als regelmäßiger Informationszeitraum bleibt offen."
    (statementRules overdraft {cycle with legallyMonthlyRegular := .unknown} (.recorded statement)),
  demo "legacy-indefinite" "Der ursprüngliche Einräumungsvertrag bestand schon vor dem 20. November 2026, ist unbefristet und wird für diese Frage durch die Übergangsausnahme erfasst."
    (statementRules (asOlder .yes) cycle),
  demo "legacy-fixed" "Der ursprüngliche Einräumungsvertrag bestand vor dem 20. November 2026 und ist nachweislich befristet. Der geprüfte Übergangstatbestand greift nicht."
    (statementRules (asOlder .no) cycle),
  demo "borrowing-rate-increase" "Der variable Sollzinssatz steigt. Die zugeordnete Mitteilung enthält alle einschlägigen Angaben und geht vorher zu."
    (increaseRules overdraft increase (.recorded rateAdvice)),
  demo "rate-decrease" "Der Sollzinssatz sinkt bei sonst gleichem Vorgang."
    (increaseRules overdraft {increase with new := 250} (.recorded rateAdvice)),
  demo "cost-increase" "Eine vereinbarte sonstige Kostenposition steigt und wird mit den entsprechend beurteilten Pflichtangaben vor der Änderung mitgeteilt."
    (increaseRules overdraft costIncrease .unknown (.recorded costAdvice)),
  demo "cost-not-agreed" "Ein behaupteter Kostenanstieg betrifft nachweislich keine vereinbarte Kostenposition."
    (increaseRules overdraft {costIncrease with changeOfAgreedCost := .no} .unknown (.recorded costAdvice)),
  demo "thirty-days-valid" "Teilkündigung am 1. Januar. Mitteilung am 2. Januar mit bestätigtem vollem dreißigtägigen Vorlauf vor der Kürzung zum 1. Februar."
    plan.rules,
  demo "twenty-nine-days" "Die vollständig übermittelte Mitteilung geht einen Tag später ein. Es bleiben 29 Kalendertage bis zur Kürzung."
    ({plan with notice := .recorded {cancellationNotice with received := january 3}}.rules),
  demo "thirtieth-day-open" "Abstand der bezeichneten Kalendertage beträgt dreißig Tage. Die rechtlich volle Grenzwirkung an diesem Datum ist nicht bezeugt."
    ({plan with notice := .recorded {cancellationNotice with actualBoundaryMeetsFullLead := .unknown}}.rules),
  demo "notice-required-with-effective-date-open" "Die rechtmäßige Kündigungserklärung und die Mitteilung sind belegt. Der genaue Wirksamkeitszeitpunkt bleibt für die Vorlaufprüfung offen."
    unknownEffectiveDate.rules,
  demo "immediate-effect-and-missed-notice" "Kündigungserklärung und zugrunde gelegte Wirkung liegen an derselben Zeitmarke. Die erst später erteilte Mitteilung verfehlt den Vorlauf."
    immediateEffect.rules,
  demo "granted-notice-medium-open" "Die Kündigungsmitteilung zur eingeräumten Überziehung geht in der vereinbarten Weise rechtzeitig zu. Der für § 492 Abs. 5 Satz 1 zusätzlich erforderliche dauerhafte Datenträger ist nicht belegt."
    directNoticeWithoutDurability.rules,
  demo "tolerated-notice-medium-independent" "Die gleichen Mitteilungstatsachen liegen im bezeugten Fall des § 505 vor. Der vereinbarte Weg ist eingehalten. Eigenständige weitere Formvorgaben sind nach der Fallakte ausgeschlossen."
    correspondingNoticeWithoutDurability.rules,
  demo "tolerated-notice-additional-form-failed" "Bei der entsprechenden Anwendung ist eine eigenständig vereinbarte Dokumentenform einschlägig und wurde nachweislich verfehlt."
    ({correspondingNoticeWithoutDurability with notice := .recorded noticeWithExplicitFormFailure}.rules),
  demo "use-of-reduced-line" "Von 780 EUR in Anspruch genommener Überziehung liegen bei neuer Grenze 600 EUR genau 180 EUR im gekündigten Teil. Die Belege weisen zwölf gleiche Monatsraten vor Einleitung aus."
    plan.rules,
  demo "twelve-instalments-extra-fee" "Das Angebot hat zwölf gleiche Monatsraten, sieht für den genutzten Teil aber zusätzliche Kosten vor."
    ({plan with repaymentOffer := .recorded {repayment with noAdditionalCost := .no}}.rules),
  demo "bad-portion" "Das Angebot bezieht sich auf die gesamten 780 EUR. Die dokumentierte Kürzung erfasst davon 180 EUR."
    ({plan with repaymentOffer := .recorded {repayment with amount := 780}}.rules),
  demo "earlier-borrower-repayment" "Der Darlehensnehmer entscheidet vor Einleitung der Zwangsvollstreckung nachweislich, den gekündigten Teil früher zurückzuzahlen."
    ({plan with earlierChoice := .recorded earlyChoice}.rules),
  demo "choice-after-enforcement" "Die eigene frühere Rückzahlungsentscheidung liegt erst nach der bezeugten Einleitung der Zwangsvollstreckung. Sie ändert die historische Angebotspflicht nicht."
    ({plan with earlierChoice := .recorded {earlyChoice with made := .occurred (dated 2027 2 13)}}.rules),
  demo "corresponding-section-505" "Für die geduldete Überziehung ist die entsprechende Anwendung des § 504 Abs. 2 auf die konkret bezeichnete Kürzung rechtlich bezeugt."
    ({plan with application := .section505 corresponding}.rules)]

end Examples

def package : Package :=
  ⟨"consumer-overdraft", "Eingeräumte Überziehungsmöglichkeiten und Kündigung (§ 504 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.ConsumerOverdraft
