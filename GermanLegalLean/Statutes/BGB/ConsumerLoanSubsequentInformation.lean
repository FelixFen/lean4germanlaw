import GermanLegalLean.Statutes.BGB.ConsumerLoanFormAndContent

namespace GermanLegalLean.BGB.ConsumerLoanSubsequentInformation

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Facts Assessment)
open ConsumerLoanPrecontractInformation (observedConclusion)
open ConsumerLoanContractForm (LoanCommunication)
open ConsumerLoanFormAndContent (LaterNotice)
open LoanObligations (LoanRef)

abbrev rolloverSource := "bgb.493.1.1.inform-about-willingness-before-end-of-fixed-rate"
abbrev rateOfferSource := "bgb.493.1.2.include-rate-available-at-notice"
abbrev continuationSource := "bgb.493.2.1.inform-before-loan-ends"
abbrev continuationDetailsSource := "bgb.493.2.2.current-required-precontract-information"
abbrev adjustmentSource := "bgb.493.3.1.rate-adjustment-after-article-247-notice"
abbrev deviationSource := "bgb.493.3.2.reference-rate-and-auction-derogations"
abbrev exchangeTriggerSource := "bgb.493.4.1.warn-promptly-above-twenty-percent"
abbrev exchangeMediumSource := "bgb.493.4.2.1.durable-medium"
abbrev exchangeBalanceSource := "bgb.493.4.2.2.describe-change-in-outstanding-balance"
abbrev exchangeOptionsSource := "bgb.493.4.2.3.explain-conversion-and-other-relevant-options"
abbrev exchangeRecurringSource := "bgb.493.4.2.4.repeat-until-below-twenty-percent"
abbrev exchangeAnalogousSource := "bgb.493.4.3.analogous-home-currency-and-other-income-or-assets"
abbrev earlyRepaymentSource := "bgb.493.5.1.prompt-durable-information-on-intended-prepayment"
abbrev repaymentPermittedSource := "bgb.493.5.2.1.state-if-prepayment-is-permitted"
abbrev repaymentAmountSource := "bgb.493.5.2.2.state-payoff-amount-if-permitted"
abbrev compensationSource := "bgb.493.5.2.3.state-applicable-early-compensation"
abbrev assumptionsSource := "bgb.493.5.3.disclose-justified-assumptions"
abbrev assignmentSource := "bgb.493.6.assignee-also-owes-duties-with-agreed-exception"
abbrev changesSource := "bgb.493.7.contract-change-information-before-amendment"
abbrev descriptionSource := "bgb.493.7.1.description-consent-or-statutory-explanation"
abbrev changeTimelineSource := "bgb.493.7.2.implementation-timeline"
abbrev complaintsSource := "bgb.493.7.3.complaint-means-deadline-and-authority"

private def fact (src label : String) (evidence : Evidence) : Guard := .fact label evidence [src]

private def branch (id : String) (sources : List String) (f : Facts) (outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨"subsequent-loan-info-" ++ id, sources, f.context.subject, outcome, guard,
    if guard.established then eventAt else none⟩

private def foundTick (o : Observation) := o.when?.bind Moment.tick?

private def after (first second : Observation) (src label : String) (strict : Bool := true)
    (ties : Evidence := .unknown) : Guard :=
  match first.when?, second.when? with
  | some a, some b =>
    if !(a.noLaterThan b) then .check label false
    else if !strict || !(b.noLaterThan a) then .check label true
    else fact src (label ++ " bei gleicher Zeitmarke") ties
  | _, _ => fact src label .unknown

private def modernScope (f : Facts) (paraSeven : Bool := false) : Guard :=
  .all [f.withinScope (.bgb493 paraSeven), f.context.formed]

structure LegalEndpoint where
  reference : LoanRef
  id : String
  atTime : Option Moment
  isLegallySpecifiedForThisLoan : Evidence := .unknown
  deriving Repr

def LegalEndpoint.knownTime (e : LegalEndpoint) : Option Moment :=
  if e.isLegallySpecifiedForThisLoan == .yes then e.atTime else none

def LegalEndpoint.guard (e : LegalEndpoint) (f : Facts) (src : String) : Guard :=
  f.context.sameLoan e.reference src "Darlehen und Fristauslöser" (.all [
    .check "Rechtlich einschlägiges Ereignis ist bezeichnet" (!e.id.isEmpty),
    fact src "Der bezeichnete Zeitpunkt ist für genau dieses Darlehen rechtlich bestimmt" e.isLegallySpecifiedForThisLoan,
    match e.knownTime with
    | some t => after (observedConclusion f.context) (.occurred t) src "Bezeichnetes Ende liegt zeitlich nach dem Darlehensabschluss"
    | none => fact src "Rechtlich festgestellter maßgeblicher Endzeitpunkt" .unknown])

structure ThreeMonthAdvance where
  appliesToEndpoint : String
  lastTime : Option Moment
  isLegallyCalculatedThreeMonthBoundary : Evidence := .unknown
  deriving Repr

def ThreeMonthAdvance.knownTime (w : ThreeMonthAdvance) : Option Moment :=
  if w.isLegallyCalculatedThreeMonthBoundary == .yes then w.lastTime else none

def ThreeMonthAdvance.guard (w : ThreeMonthAdvance) (e : LegalEndpoint) (src : String) : Guard :=
  .all [.check "Dreimonatsfrist gehört zum konkret bezeichneten Endereignis" (w.appliesToEndpoint == e.id),
    fact src "Die letzte rechtlich zulässige Zeitmarke ergibt sich aus drei Kalendermonaten Vorlauf"
      w.isLegallyCalculatedThreeMonthBoundary,
    match w.knownTime, e.knownTime with
    | some deadline, some ending => after (.occurred deadline) (.occurred ending) src "Unterrichtungsgrenze liegt vor dem Vertrags- oder Bindungsende"
    | _, _ => fact src "Maßgebliche kalendarische Grenze oder konkretes Endereignis" .unknown]

structure RenewalBasis where
  fixedUntil : LegalEndpoint
  repaymentAt : LegalEndpoint
  relevantInterestActuallyFixed : Evidence := .unknown
  advance : ThreeMonthAdvance
  deriving Repr

def RenewalBasis.guard (b : RenewalBasis) (f : Facts) : Guard :=
  let src := rolloverSource
  .all [modernScope f, b.fixedUntil.guard f src, b.repaymentAt.guard f src,
    fact src "Sollzinssatz ist für den bezeichneten Zeitraum gebunden" b.relevantInterestActuallyFixed,
    (match b.fixedUntil.knownTime, b.repaymentAt.knownTime with
      | some rate, some payoff => after (.occurred rate) (.occurred payoff) src
          "Sollzinsbindung endet strikt vor der bestimmten Rückzahlungszeit" true .no
      | _, _ => fact src "Reihenfolge der Sollzinsbindungs- und Rückzahlungszeit" .unknown)]

structure NegotiationReply where
  message : LoanCommunication
  concernedEndpoint : String
  declaredReadiness : Evidence := .unknown
  clearlyCommunicatesWhetherReady : Evidence := .unknown
  includesTheRateActuallyOfferedAtThisTime : Evidence := .unknown
  includesInformationApplicableAtNoticeUnder491aOne : Evidence := .unknown
  deriving Repr

def NegotiationReply.guard (m : NegotiationReply) (f : Facts) (endpoint : LegalEndpoint) (src : String) : Guard :=
  .all [m.message.guard f.context .lenderToBorrower src,
    after (observedConclusion f.context) m.message.received src "Anschlussmitteilung ging beim oder nach dem zugeordneten Darlehensabschluss zu" false,
    .check "Mitteilung betrifft den genau bezeichneten Anschlussvorgang" (m.concernedEndpoint == endpoint.id),
    fact src "Mitteilung erklärt, ob für den konkret bezeichneten Anschluss Bereitschaft besteht"
      m.clearlyCommunicatesWhetherReady]

def NegotiationReply.timely (m : NegotiationReply) (w : ThreeMonthAdvance) (e : LegalEndpoint) (src : String) : Guard :=
  .all [w.guard e src,
    match w.knownTime with
    | some t => after m.message.received (.occurred t) src "Mitteilung erfolgt spätestens an der rechtlich bestimmten Dreimonatsgrenze" false
    | none => fact src "Konkrete Grenze für die zugeordnete Mitteilung" .unknown]

def renewalInformationRule (f : Facts) (b : RenewalBasis) : Branch String :=
  branch "renewal-information-required" [rolloverSource] f
    "Der Darlehensgeber hat spätestens drei Monate vor Ende der früher ablaufenden Sollzinsbindung mitzuteilen, ob er zu einer neuen Sollzinsbindung bereit ist."
    (b.guard f)

def renewalInformationGivenRule (f : Facts) (b : RenewalBasis) (m : NegotiationReply) : Branch String :=
  branch "renewal-information-received-in-time" [rolloverSource] f
    "Die Mitteilung über die Bereitschaft zu einer neuen Sollzinsbindung ist am maßgeblichen Tag rechtzeitig erfolgt."
    (.all [b.guard f, m.guard f b.fixedUntil rolloverSource, m.timely b.advance b.fixedUntil rolloverSource])
    (foundTick m.message.received)

def offeredRateRule (f : Facts) (b : RenewalBasis) (m : NegotiationReply) (performed : Bool := false) : Branch String :=
  let src := rateOfferSource
  branch (if performed then "concrete-offered-rate-was-included" else "include-the-offered-rate") [src] f
    (if performed then "Die Mitteilung benennt den gerade zum Informationszeitpunkt angebotenen Sollzinssatz."
     else "Wenn die Darlehensgeberseite den Anschluss zur Sollzinsbindung angeboten hat, muss die Mitteilung den dabei aktuell angebotenen Sollzinssatz enthalten.")
    (.all [b.guard f, m.guard f b.fixedUntil src,
      fact src "Bereitschaft zur neuen Sollzinsbindungsabrede wurde gegenüber dem Darlehensnehmer erklärt" m.declaredReadiness,
      if performed then fact src "Mitteilung enthält den genau zu diesem Zeitpunkt tatsächlich angebotenen Sollzinssatz"
        m.includesTheRateActuallyOfferedAtThisTime else .top]) (foundTick m.message.received)

def continuationInformationRule (f : Facts) (ending : LegalEndpoint) : Branch String :=
  branch "extension-information-required" [continuationSource] f
    "Vor dem rechtlich feststehenden Darlehensende muss der Darlehensgeber spätestens mit drei Monaten Vorlauf erklären, ob er zur Fortführung bereit ist."
    (.all [modernScope f, ending.guard f continuationSource])

def continuationInformationGivenRule (f : Facts) (e : LegalEndpoint) (w : ThreeMonthAdvance) (m : NegotiationReply) : Branch String :=
  let src := continuationSource
  branch "extension-information-received-in-time" [src] f
    "Die Information über die Bereitschaft zur Fortführung des Darlehensverhältnisses wurde rechtzeitig gegeben."
    (.all [(continuationInformationRule f e).guard, m.guard f e src, m.timely w e src]) (foundTick m.message.received)

def continuationDetailsRule (f : Facts) (e : LegalEndpoint) (m : NegotiationReply) (performed : Bool := false) : Branch String :=
  let src := continuationDetailsSource
  branch (if performed then "current-continuation-details-were-included" else "include-current-continuation-details") [src] f
    (if performed then "Die Fortführungsmitteilung enthält die zum Informationszeitpunkt gültigen Pflichtangaben nach § 491a Abs. 1."
     else "Bei erklärter Fortführungsbereitschaft muss die Mitteilung die dann gültigen Pflichtangaben nach § 491a Abs. 1 enthalten.")
    (.all [(continuationInformationRule f e).guard, m.guard f e src,
      fact src "Fortführungsbereitschaft wurde in der konkreten Mitteilung erklärt" m.declaredReadiness,
      if performed then fact src "Genau die damals aktuell erforderlichen und für diese Fortführung einschlägigen Art.-247-Angaben sind in der Mitteilung enthalten"
        m.includesInformationApplicableAtNoticeUnder491aOne else .top]) (foundTick m.message.received)

structure RateAdjustment where
  reference : LoanRef
  id : String
  evaluatedAdjustment : Observation
  variableRateClauseForThisChange : Evidence := .unknown
  deriving Repr

structure AdjustmentNotice where
  documents : LaterNotice
  forAdjustment : String
  timely : Evidence := .unknown
  describesNewBorrowingRate : Evidence := .unknown
  describesNewInstalmentAmount : Evidence := .unknown
  numberOrDatesChange : Evidence := .unknown
  describesApplicableNumberAndDates : Evidence := .unknown
  receivedBeforeEffectAtSameMark : Evidence := .unknown
  deriving Repr

private def rateNoticeType (n : LaterNotice) : Guard :=
  match n.kind with
  | .rateAdjustment493Three => .top
  | .unknown => fact adjustmentSource "Art der Sollzinsänderungsunterrichtung" .unknown
  | .disputed => fact adjustmentSource "Art der Sollzinsänderungsunterrichtung" .disputed
  | _ => .bottom

def RateAdjustment.scope (r : RateAdjustment) (f : Facts) (n : LaterNotice) : Guard :=
  let src := adjustmentSource
  f.context.sameLoan r.reference src "Konkrete Zinsanpassung" (.all [
    (match n.version with
      | .current => modernScope f
      | _ => .all [rateNoticeType n, n.scope f]),
    .check "Sollzinsänderung ist als eigener Vorgang bezeichnet" (!r.id.isEmpty),
    r.evaluatedAdjustment.seen f.context.asOf "Geprüfter Wirksamkeitstermin der Zinsanpassung" [src],
    after (observedConclusion f.context) r.evaluatedAdjustment src "Zinsanpassung betrifft die Zeit nach Vertragsschluss" false,
    fact src "Das bezeichnete Darlehen hat für diese Anpassung einen veränderlichen Sollzinssatz" r.variableRateClauseForThisChange])

def AdjustmentNotice.rule (n : AdjustmentNotice) (r : RateAdjustment) (f : Facts) : Guard :=
  let src := adjustmentSource
  .all [r.scope f n.documents, rateNoticeType n.documents,
    .check "Die Nachricht betrifft genau die geprüfte Zinsanpassung" (n.forAdjustment == r.id),
    (ConsumerLoanFormAndContent.postContractMediumSatisfiedRule f n.documents).guard,
    after n.documents.communication.received r.evaluatedAdjustment src "Unterrichtung lag vor der Wirksamkeit der Zinsanpassung" true
      n.receivedBeforeEffectAtSameMark,
    fact src "Unterrichtung war für genau diese Anpassung rechtzeitig" n.timely,
    fact src "Angepasster Sollzinssatz ist genannt" n.describesNewBorrowingRate,
    fact src "Höhe der angepassten Teilzahlungen ist genannt" n.describesNewInstalmentAmount,
    .any [.deny (fact src "Zahl oder Fälligkeit der Teilzahlungen ändern sich" n.numberOrDatesChange),
      fact src "Die geänderte Zahl und die geänderten Fälligkeiten sind vollständig genannt" n.describesApplicableNumberAndDates]]

def adjustmentAfterNoticeRule (f : Facts) (r : RateAdjustment) (n : AdjustmentNotice) : Branch String :=
  branch "previous-timely-interest-adjustment-information" [adjustmentSource] f
    "Die rechtzeitige Unterrichtung vor dem konkret geprüften Zeitpunkt der Zinsanpassung erfüllt § 493 Abs. 3 Satz 1 im Regelweg."
    (n.rule r f) (foundTick r.evaluatedAdjustment)

structure PublicReferenceAccess where
  premisesAccessible : Evidence := .unknown
  websiteOperated : Evidence := .unknown
  websiteAccessibleIfOperated : Evidence := .unknown
  mobileAppOperated : Evidence := .unknown
  mobileAppAccessibleIfOperated : Evidence := .unknown
  deriving Repr

def PublicReferenceAccess.guard (a : PublicReferenceAccess) : Guard :=
  let src := deviationSource
  .all [fact src "Referenzzinssatz ist in den Geschäftsräumen für den Darlehensnehmer einsehbar" a.premisesAccessible,
    .any [.deny (fact src "Darlehensgeber verfügt über einen Internetauftritt" a.websiteOperated),
      fact src "Derselbe Referenzzinssatz ist online einsehbar" a.websiteAccessibleIfOperated],
    .any [.deny (fact src "Darlehensgeber verfügt über eine mobile Anwendung" a.mobileAppOperated),
      fact src "Derselbe Referenzzinssatz ist in der mobilen Anwendung einsehbar" a.mobileAppAccessibleIfOperated]]

structure ReferenceDeviation where
  link : String
  variationCausedByChangeOfThisReferenceRate : Evidence := .unknown
  differingEffectiveTimeValidlyAgreed : Evidence := .unknown
  periodicDutyForAllArticle247ItemsAgreed : Evidence := .unknown
  mortgageDutyToDiscloseNewReferenceRateAgreed : Evidence := .unknown
  referenceAccess : PublicReferenceAccess
  deriving Repr

def ReferenceDeviation.guard (d : ReferenceDeviation) (r : RateAdjustment) (n : LaterNotice) (f : Facts) : Guard :=
  let src := deviationSource
  .all [r.scope f n,
    .check "Abweichende Vereinbarung betrifft dieselbe Sollzinsanpassung" (d.link == r.id),
    fact src "Zinsanpassung beruht auf einer Änderung dieses Referenzzinssatzes" d.variationCausedByChangeOfThisReferenceRate,
    fact src "Konkreter abweichender Wirksamkeitszeitpunkt wurde wirksam vereinbart" d.differingEffectiveTimeValidlyAgreed,
    fact src "Vertrag schreibt die regelmäßige Unterrichtung über alle erforderlichen Angaben vor" d.periodicDutyForAllArticle247ItemsAgreed,
    .any [.deny f.immovable,
      fact src "Beim Immobiliar-Verbraucherdarlehen umfasst die Vertragspflicht auch den neuen Referenzzinssatz"
        d.mortgageDutyToDiscloseNewReferenceRateAgreed],
    d.referenceAccess.guard]

structure AuctionDeviation where
  link : String
  auction : Observation
  notified : LoanCommunication
  medium : ConsumerLoanPrecontractInformation.Medium
  inCapitalMarketAuction : Evidence := .unknown
  couldNotInformAboutActualRateBeforeChange : Evidence := .unknown
  explainsActualAuctionProcess : Evidence := .unknown
  explainsPossibleRateImpact : Evidence := .unknown
  announcedInTime : Evidence := .unknown
  beforeAuctionAtSameMark : Evidence := .unknown
  deriving Repr

def AuctionDeviation.guard (a : AuctionDeviation) (r : RateAdjustment) (n : LaterNotice) (f : Facts) : Guard :=
  let src := deviationSource
  .all [r.scope f n, f.immovable,
    .check "Versteigerungsverfahren und genau diese Sollzinsänderung sind zugeordnet" (a.link == r.id),
    a.auction.seen f.context.asOf "Zugeordnete Versteigerung am Kapitalmarkt" [src],
    a.notified.guard f.context .lenderToBorrower src,
    a.medium.durable src,
    after a.notified.received a.auction src "Unterrichtung ging vor der Versteigerung zu" true a.beforeAuctionAtSameMark,
    after a.auction r.evaluatedAdjustment src "Sollzinsänderung folgt aus derselben zuvor oder gleichzeitig festgelegten Versteigerung" false,
    fact src "Derselbe Sollzinssatz wird durch Versteigerung am Kapitalmarkt festgelegt" a.inCapitalMarketAuction,
    fact src "Darlehensgeber konnte deshalb zuvor nicht über den tatsächlich geänderten Zinssatz informieren"
      a.couldNotInformAboutActualRateBeforeChange,
    fact src "Information bezog sich rechtzeitig auf dieses Verfahren" a.announcedInTime,
    fact src "Bevorstehendes Verfahren wurde erklärt" a.explainsActualAuctionProcess,
    fact src "Mögliche Auswirkung auf Sollzinssatz wurde erklärt" a.explainsPossibleRateImpact]

def referenceAdjustmentExceptionRule (f : Facts) (r : RateAdjustment) (n : LaterNotice) (d : ReferenceDeviation) : Branch String :=
  branch "reference-rate-agreed-deviation" [deviationSource] f
    "Der gesondert vereinbarte Zeitpunkt ist im Referenzzinszweig des Art. 247 § 15 Abs. 2 zulässig. Vertragliche Informationspflichten und Einsichtsmöglichkeiten sind belegt."
    (d.guard r n f) (foundTick r.evaluatedAdjustment)

def auctionAdjustmentExceptionRule (f : Facts) (r : RateAdjustment) (n : LaterNotice) (a : AuctionDeviation) : Branch String :=
  branch "capital-market-auction-deviation" [deviationSource] f
    "Für diese am Kapitalmarkt versteigerte Änderung greift der Ankündigungsweg nach Art. 247 § 15 Abs. 3."
    (a.guard r n f) (foundTick r.evaluatedAdjustment)

inductive ExchangeBasis where
  | foreignCurrency503 (concreteDefinedCurrencyUnder503 : Evidence)
  | residenceCurrencyWithForeignResources (homeMemberStateAndCurrency : Evidence)
      (mostlyForeignIncomeOrRepaymentAssetsAtCreditworthinessReview : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure ForeignCurrencyLoan where
  reference : LoanRef
  contractualCurrency : String
  effectiveComparisonCurrency : String
  basis : ExchangeBasis
  deriving Repr

def ForeignCurrencyLoan.isAnalogous (p : ForeignCurrencyLoan) : Guard :=
  let src := exchangeAnalogousSource
  match p.basis with
  | .residenceCurrencyWithForeignResources atResidence atReview => .all [
      fact src "Darlehen lautet auf die Währung des Mitgliedstaats des Wohnsitzes bei Abschluss" atResidence,
      fact src "Bei der maßgeblichen Kreditwürdigkeitsprüfung überwiegt anderes Einkommen oder Rückzahlungsvermögen in einer anderen Währung"
        atReview]
  | .foreignCurrency503 _ | .outside => .bottom
  | .unknown => fact src "Entsprechende Anwendungsgrundlage für das konkrete Darlehen" .unknown
  | .disputed => fact src "Entsprechende Anwendungsgrundlage für das konkrete Darlehen" .disputed

def ForeignCurrencyLoan.scope (p : ForeignCurrencyLoan) (f : Facts) : Guard :=
  let src := exchangeTriggerSource
  f.context.sameLoan p.reference src "Währungsbewertung" (.all [modernScope f, f.immovable,
    .check "Vertragswährung und andere Vergleichswährung sind bestimmt"
      (!p.contractualCurrency.isEmpty && !p.effectiveComparisonCurrency.isEmpty &&
        p.contractualCurrency != p.effectiveComparisonCurrency),
    match p.basis with
    | .foreignCurrency503 e => fact src "Bezeichnetes Darlehen erfüllt den Fremdwährungstatbestand nach § 503 Abs. 1 Satz 1, gegebenenfalls Satz 3" e
    | .residenceCurrencyWithForeignResources _ _ => p.isAnalogous
    | .outside => .bottom
    | .unknown => fact src "Fremdwährungstatbestand oder entsprechender Anwendungsfall" .unknown
    | .disputed => fact src "Fremdwährungstatbestand oder entsprechender Anwendungsfall" .disputed])

inductive ExchangeMeasure where
  | outstandingBalance | periodicInstalments
  deriving BEq, Repr

structure ExchangeValuation where
  reference : LoanRef
  measure : ExchangeMeasure
  currency : String
  valued : Observation
  amountAtOriginalExchangeRate : Nat
  amountAtCurrentExchangeRate : Nat
  properSameDebtAtBothRates : Evidence := .unknown
  originalAndCurrentRatesLegallyDetermined : Evidence := .unknown
  deriving Repr

def ExchangeValuation.guard (v : ExchangeValuation) (p : ForeignCurrencyLoan) (f : Facts) : Guard :=
  let src := exchangeTriggerSource
  f.context.sameLoan v.reference src "Wechselkursvergleiche" (.all [
    .check "Untersuchung betrifft dieselbe Landes- oder gesetzlich abweichende Bezugswährung"
      (v.currency == p.effectiveComparisonCurrency),
    v.valued.seen f.context.asOf "Geprüfter Vergleichszeitpunkt" [src],
    after (observedConclusion f.context) v.valued src "Vergleich wird nach Darlehensabschluss bewertet" false,
    .check "Wert zum Referenzkurs ist positiv" (0 < v.amountAtOriginalExchangeRate),
    fact src "Beide Werte rechnen dieselbe Restschuld oder dieselben regelmäßigen Raten in der einschlägigen Währung um"
      v.properSameDebtAtBothRates,
    fact src "Vergleich verwendet belegten Wechselkurs bei Vertragsschluss und den belegten geänderten Kurs"
      v.originalAndCurrentRatesLegallyDetermined])

def ExchangeValuation.compareTwenty (v : ExchangeValuation) (above : Bool) : Bool :=
  if above then 120 * v.amountAtOriginalExchangeRate < 100 * v.amountAtCurrentExchangeRate
  else 100 * v.amountAtCurrentExchangeRate < 120 * v.amountAtOriginalExchangeRate

def ExchangeValuation.threshold (v : ExchangeValuation) (p : ForeignCurrencyLoan) (f : Facts) (above : Bool) : Guard :=
  let verified := v.guard p f
  if verified.established then .all [verified,
    .check (if above then "Gegenwert ist um mehr als 20 Prozent gestiegen" else "Gegenwert liegt unter der gesetzlichen 20-Prozent-Grenze")
      (v.compareTwenty above)]
  else verified

def immediateExchangeInformationRule (f : Facts) (p : ForeignCurrencyLoan) (v : ExchangeValuation) : Branch String :=
  branch "immediate-exchange-warning" [exchangeTriggerSource] f
    "Der Darlehensgeber muss wegen des belegten Wertanstiegs um mehr als 20 Prozent unverzüglich informieren."
    (.all [p.scope f, v.threshold p f true]) (foundTick v.valued)

def analogousExchangeInformationRule (f : Facts) (p : ForeignCurrencyLoan) (v : ExchangeValuation) : Branch String :=
  branch "analogous-home-currency-and-foreign-resources" [exchangeAnalogousSource] f
    "Die Informationspflicht gilt entsprechend bei einem Kredit in der Wohnsitzwährung und der belegten überwiegenden anderen Einkommens- oder Vermögenswährung."
    (.all [(immediateExchangeInformationRule f p v).guard, p.isAnalogous]) (foundTick v.valued)

structure RepeatedExchangeCheck where
  firstAbove : ExchangeValuation
  current : ExchangeValuation
  noInterveningDropBelowTwenty : Evidence := .unknown
  dueAtRegularInterval : Evidence := .unknown
  deriving Repr

def repeatedExchangeInformationRule (f : Facts) (p : ForeignCurrencyLoan) (s : RepeatedExchangeCheck) : Branch String :=
  let src := exchangeRecurringSource
  branch "repeat-exchange-warning-until-below-boundary" [src] f
    "Seit einem früheren Überschreiten wird bei diesem Prüfintervall weiter informiert. Genau 20 Prozent sind noch keine Unterschreitung."
    (.all [p.scope f, s.firstAbove.threshold p f true, s.current.guard p f,
      .check "Verlauf betrifft dieselbe Art von Restschuld- oder Ratenbewertung" (s.firstAbove.measure == s.current.measure),
      after s.firstAbove.valued s.current.valued src "Wiederholungsprüfung folgt der früheren Überschreitung",
      .deny (s.current.threshold p f false),
      fact src "Seit dem bezeichneten Überschreiten ist die Grenze zwischenzeitlich nicht wieder unterschritten worden"
        s.noInterveningDropBelowTwenty,
      fact src "Der betrachtete Zeitpunkt ist ein einschlägiger regelmäßiger Informationszeitpunkt" s.dueAtRegularInterval])
    (foundTick s.current.valued)

structure ExchangeNotice where
  communication : LoanCommunication
  medium : ConsumerLoanPrecontractInformation.Medium
  forMeasure : ExchangeMeasure
  concernsPreciselyThisExchangeValuation : Evidence := .unknown
  genuinelyPromptWhenRequired : Evidence := .unknown
  explainsActualOutstandingBalanceChange : Evidence := .unknown
  includesSection503ConversionAndConditions : Evidence := .unknown
  additionalAlternativesApplicable : Evidence := .unknown
  describesApplicableOtherOptions : Evidence := .unknown
  rightToConvertExistsAtThisNotice : Evidence := .unknown
  correctlyExplainsNoConversionRight : Evidence := .unknown
  deriving Repr

def ExchangeNotice.observedGuard (m : ExchangeNotice) (f : Facts) (v : ExchangeValuation) : Guard :=
  let src := exchangeMediumSource
  .all [m.communication.guard f.context .lenderToBorrower src,
    .check "Mitteilung betrifft dieselbe Wechselkursfolge" (m.forMeasure == v.measure),
    after v.valued m.communication.received src "Mitteilung gehört zur festgestellten Wechselkursbewertung" false,
    fact src "Diese Mitteilung bezieht sich tatsächlich auf den bezeichneten Wechselkursbefund"
      m.concernsPreciselyThisExchangeValuation]

def ExchangeNotice.conversionDisclosure (m : ExchangeNotice) : Guard :=
  let src := exchangeOptionsSource
  let right := fact src "Umwandlungsrecht nach § 503 ist im bezeichneten Fall zur relevanten Mitteilung rechtlich verfügbar"
    m.rightToConvertExistsAtThisNotice
  .any [.all [right, fact src "Hinweis auf eine rechtlich bestehende Umstellungsmöglichkeit und ihre Bedingungen ist enthalten"
        m.includesSection503ConversionAndConditions],
    .all [.deny right, fact src "Mitteilung erklärt das konkret festgestellte Fehlen eines Umwandlungsrechts nach § 503"
        m.correctlyExplainsNoConversionRight]]

def ExchangeNotice.details (m : ExchangeNotice) (f : Facts) (v : ExchangeValuation) : Guard :=
  .all [m.observedGuard f v, m.medium.durable exchangeMediumSource,
    fact exchangeBalanceSource "Veränderung des Restbetrags ist in der maßgeblichen Landeswährung angegeben"
      m.explainsActualOutstandingBalanceChange,
    m.conversionDisclosure,
    .any [.deny (fact exchangeOptionsSource "Weitere Möglichkeiten zur Begrenzung des Wechselkursrisikos sind einschlägig"
        m.additionalAlternativesApplicable),
      fact exchangeOptionsSource "Erforderliche weitere Möglichkeiten sind erläutert" m.describesApplicableOtherOptions]]

def exchangeNoticeGivenRule (f : Facts) (p : ForeignCurrencyLoan) (v : ExchangeValuation) (m : ExchangeNotice) : Branch String :=
  branch "immediate-information-contains-exchange-details" [exchangeMediumSource, exchangeBalanceSource, exchangeOptionsSource] f
    "Die unverzügliche Unterrichtung auf dauerhaftem Datenträger erläutert Restbetragsänderung, Rechtslage zur Umwandlung und einschlägige weitere Möglichkeiten."
    (.all [(immediateExchangeInformationRule f p v).guard, m.details f v,
      fact exchangeTriggerSource "Im konkreten Fall ist die Unterrichtung unverzüglich" m.genuinelyPromptWhenRequired])
    (foundTick m.communication.received)

def repeatedExchangeNoticeGivenRule (f : Facts) (p : ForeignCurrencyLoan) (r : RepeatedExchangeCheck)
    (m : ExchangeNotice) : Branch String :=
  branch "repeated-information-contains-exchange-details"
    [exchangeRecurringSource, exchangeMediumSource, exchangeBalanceSource, exchangeOptionsSource] f
    "Die für den konkreten regelmäßigen Zeitpunkt geschuldete Unterrichtung enthält die erforderlichen Wechselkursinformationen auf dauerhaftem Datenträger."
    (.all [(repeatedExchangeInformationRule f p r).guard, m.details f r.current,
      fact exchangeRecurringSource "Wiederholungsmitteilung wurde im gesetzlich einschlägigen Intervall übermittelt"
        m.genuinelyPromptWhenRequired]) (foundTick m.communication.received)
structure EarlyRepaymentRequest where
  message : LoanCommunication
  announcesIntendedEarlyRepaymentForThisLoan : Evidence := .unknown
  scopeOfIntendedRepayment : String
  deriving Repr

def EarlyRepaymentRequest.guard (r : EarlyRepaymentRequest) (f : Facts) : Guard := .all [
  modernScope f, f.immovable, r.message.guard f.context .borrowerToLender earlyRepaymentSource,
  after (observedConclusion f.context) r.message.received earlyRepaymentSource
    "Die Mitteilung der Rückzahlungsabsicht gehört zum bestehenden Darlehen" false,
  .check "Beabsichtigter Umfang der Rückzahlung ist bezeichnet" (!r.scopeOfIntendedRepayment.isEmpty),
  fact earlyRepaymentSource "Mitteilung beinhaltet die beabsichtigte vorzeitige Rückzahlung in diesem Umfang"
    r.announcesIntendedEarlyRepaymentForThisLoan]

structure RepaymentInformation where
  reply : LoanCommunication
  matchesRequest : String
  medium : ConsumerLoanPrecontractInformation.Medium
  prompt : Evidence := .unknown
  explainsLegallyDeterminedAdmissibilityUnder500 : Evidence := .unknown
  admissible : Evidence := .unknown
  statesTheCorrectPayoffAmount : Evidence := .unknown
  compensationInScopeUnder502 : Evidence := .unknown
  statesTheCorrectCompensationAmount : Evidence := .unknown
  reliesOnAssumptions : Evidence := .unknown
  assumptionsComprehensible : Evidence := .unknown
  assumptionsFactuallyJustified : Evidence := .unknown
  assumptionsDisclosedAsSuch : Evidence := .unknown
  deriving Repr

def prepaymentInformationDutyRule (f : Facts) (r : EarlyRepaymentRequest) : Branch String :=
  branch "durable-prompt-information-on-requested-prepayment" [earlyRepaymentSource] f
    "Bei einer Mitteilung der beabsichtigten vorzeitigen Rückzahlung muss der Darlehensgeber unverzüglich auf dauerhaftem Datenträger die erforderlichen Informationen übermitteln."
    (r.guard f) (foundTick r.message.received)

def prepaymentInformationGivenRule (f : Facts) (r : EarlyRepaymentRequest) (i : RepaymentInformation) : Branch String :=
  let src := earlyRepaymentSource
  branch "concrete-prepayment-reply-meets-requirements" [src, repaymentPermittedSource, repaymentAmountSource, compensationSource, assumptionsSource] f
    "Die Antwort enthält die gebotenen Auskünfte zur Zulässigkeit, zum Rückzahlungsbetrag, zur einschlägigen Entschädigung und zu gegebenenfalls zugrunde gelegten Annahmen."
    (.all [r.guard f, i.reply.guard f.context .lenderToBorrower src,
      .check "Antwort gehört zum selben bezeichneten Rückzahlungsvorhaben" (i.matchesRequest == r.message.id),
      after r.message.received i.reply.received src "Antwort folgt dem konkret zugeordneten Rückzahlungsbegehren" false,
      i.medium.durable src, fact src "Antwort erfolgt im konkreten Fall unverzüglich" i.prompt,
      fact repaymentPermittedSource "Die Antwort erklärt die rechtliche Zulässigkeit dieser vorzeitigen Rückzahlung"
        i.explainsLegallyDeterminedAdmissibilityUnder500,
      .any [.deny (fact repaymentAmountSource "Vorzeitige Rückzahlung ist in diesem Umfang zulässig" i.admissible),
        fact repaymentAmountSource "Der für die zugelassene Rückzahlung richtige Betrag ist angegeben" i.statesTheCorrectPayoffAmount],
      .any [.deny (fact compensationSource "Angabe über Vorfälligkeitsentschädigung ist hier einschlägig" i.compensationInScopeUnder502),
        fact compensationSource "Richtige Höhe der Vorfälligkeitsentschädigung ist angegeben" i.statesTheCorrectCompensationAmount],
      .any [.deny (fact assumptionsSource "Die Informationen beruhen auf Annahmen" i.reliesOnAssumptions),
        .all [fact assumptionsSource "Annahmen für die Auskunft sind nachvollziehbar" i.assumptionsComprehensible,
          fact assumptionsSource "Annahmen sind sachlich gerechtfertigt" i.assumptionsFactuallyJustified,
          fact assumptionsSource "Annahmen wurden als solche offengelegt" i.assumptionsDisclosedAsSuch]]])
    (foundTick i.reply.received)

inductive ChangeOrigin where
  | parties (requiresBorrowerConsent : Evidence)
  | statute (legislativeBasis : String) (effectiveForThisContract : Evidence)
  | unknown | disputed
  deriving Repr

structure ContractChange where
  reference : LoanRef
  id : String
  operativeAt : Observation
  origin : ChangeOrigin
  concernsThisLoanAndIsARealChange : Evidence := .unknown
  deriving Repr

def ContractChange.scope (c : ContractChange) (f : Facts) : Guard :=
  let src := changesSource
  f.context.sameLoan c.reference src "Änderung der Verbraucherdarlehensbedingungen" (.all [
    modernScope f true,
    .check "Änderung ist einzeln bezeichnet" (!c.id.isEmpty),
    fact src "Geplante oder eintretende Änderung betrifft dieselben Vertragsbedingungen und Parteien"
      c.concernsThisLoanAndIsARealChange,
    match c.operativeAt with
    | .occurred t => after (observedConclusion f.context) (.occurred t) src "Änderung gehört zu der Zeit nach Vertragsschluss" false
    | .disputed => fact src "Maßgeblicher Änderungszeitpunkt ist umstritten" .disputed
    | _ => .top])

structure ChangeNotice where
  notice : LaterNotice
  changeId : String
  clearDescriptionOfPartyChange : Evidence := .unknown
  explainsRequiredBorrowerConsent : Evidence := .unknown
  explainsLegalChanges : Evidence := .unknown
  includesImplementationWindow : Evidence := .unknown
  includesComplaintMeans : Evidence := .unknown
  includesComplaintTimeLimit : Evidence := .unknown
  includesResponsibleAuthorityAndAddress : Evidence := .unknown
  precedesChangeAtSameMark : Evidence := .unknown
  deriving Repr

def ChangeNotice.description (n : ChangeNotice) (c : ContractChange) : Guard :=
  let src := descriptionSource
  match c.origin with
  | .parties consent => .all [fact src "Vorgeschlagene oder beabsichtigte Änderung ist klar beschrieben"
      n.clearDescriptionOfPartyChange,
      .any [.deny (fact src "Die konkrete Änderung bedarf der Zustimmung des Darlehensnehmers" consent),
        fact src "Das einschlägige Zustimmungserfordernis ist beschrieben" n.explainsRequiredBorrowerConsent]]
  | .statute basis effective => .all [
      .check "Auslösende Gesetzesänderung ist bezeichnet" (!basis.isEmpty),
      fact src "Die Gesetzesänderung wirkt sich konkret auf dieselben Vertragsbedingungen aus" effective,
      fact src "Die aus der Gesetzesänderung resultierenden Vertragsänderungen sind erläutert" n.explainsLegalChanges]
  | .unknown => fact src "Quelle der konkret beabsichtigten Vertragsänderung" .unknown
  | .disputed => fact src "Quelle der konkret beabsichtigten Vertragsänderung" .disputed

def changeInformationDutyRule (f : Facts) (c : ContractChange) : Branch String :=
  branch "advise-before-changing-loan-agreement" [changesSource] f
    "Der Darlehensgeber hat die gesetzlich bestimmten Informationen vor der konkret bezeichneten Änderung des Verbraucherdarlehensvertrags zu übermitteln."
    (c.scope f)

def changeInformationGivenRule (f : Facts) (c : ContractChange) (n : ChangeNotice) : Branch String :=
  let src := changesSource
  branch "actual-prior-contract-change-information" [src, descriptionSource, changeTimelineSource, complaintsSource] f
    "Die rechtzeitige Mitteilung beschreibt die Vertragsänderung, den Umsetzungszeitraum und die Beschwerdemöglichkeiten mit Frist und zuständiger Behörde."
    (.all [c.scope f,
      .check "Nachricht gehört zu genau derselben Änderung" (n.changeId == c.id),
      (match n.notice.kind with
        | .contractChanges493Seven => .top
        | .unknown => fact src "Zuordnung der Nachricht zu § 493 Abs. 7" .unknown
        | .disputed => fact src "Zuordnung der Nachricht zu § 493 Abs. 7" .disputed
        | _ => .bottom),
      (ConsumerLoanFormAndContent.postContractMediumSatisfiedRule f n.notice).guard,
      after n.notice.communication.received c.operativeAt src "Konkrete Information ging vor der Änderung zu" true n.precedesChangeAtSameMark,
      n.description c,
      fact changeTimelineSource "Tatsächlich geplanter Umsetzungszeitraum ist genannt" n.includesImplementationWindow,
      fact complaintsSource "Die möglichen Beschwerden des Darlehensnehmers sind angegeben" n.includesComplaintMeans,
      fact complaintsSource "Die für die Beschwerde einschlägige Frist ist angegeben" n.includesComplaintTimeLimit,
      fact complaintsSource "Bezeichnung und Anschrift der zuständigen Stelle sind genannt" n.includesResponsibleAuthorityAndAddress])
    (foundTick n.notice.communication.received)

inductive ContinuingDuty where
  | renewal (input : RenewalBasis)
  | continuation (ending : LegalEndpoint)
  | variableRate (r : RateAdjustment) (n : LaterNotice)
  | foreignExchange (p : ForeignCurrencyLoan) (v : ExchangeValuation)
  | repeatExchange (p : ForeignCurrencyLoan) (r : RepeatedExchangeCheck)
  | intendedEarlyRepayment (request : EarlyRepaymentRequest)
  | change (c : ContractChange)
  deriving Repr

def ContinuingDuty.relevant (d : ContinuingDuty) (f : Facts) : Guard :=
  match d with
  | .renewal b => b.guard f
  | .continuation e => (continuationInformationRule f e).guard
  | .variableRate r n => r.scope f n
  | .foreignExchange p v => (immediateExchangeInformationRule f p v).guard
  | .repeatExchange p r => (repeatedExchangeInformationRule f p r).guard
  | .intendedEarlyRepayment r => r.guard f
  | .change _ => fact assignmentSource "§ 493 Abs. 6 nennt nur die Pflichten aus den Absätzen 1 bis 5" .no

structure AssignedInformationDuty where
  reference : LoanRef
  assignment : String
  assignedOn : Observation
  existingLender : String
  assignee : String
  right : String
  assignmentOfPreciselyThisLoanClaimLegallyEffective : Evidence := .unknown
  dutyStillConcernsAssignedClaimAtEvaluation : Evidence := .unknown
  agreedThatOnlyOldLenderActsTowardsBorrower : Evidence := .unknown
  deriving Repr

def AssignedInformationDuty.scope (a : AssignedInformationDuty) (f : Facts) : Guard :=
  let src := assignmentSource
  f.context.sameLoan a.reference src "Abtretung" (.all [
    .check "Abtretungsereignis, Forderung, alter Darlehensgeber und neuer Gläubiger sind bezeichnet"
      (!a.assignment.isEmpty && !a.right.isEmpty && !a.assignee.isEmpty && a.assignee != a.existingLender &&
        a.existingLender == f.context.reference.lender),
    a.assignedOn.seen f.context.asOf "Wirksame Abtretung der bezeichneten Darlehensforderung" [src],
    after (observedConclusion f.context) a.assignedOn src "Wirksame Übertragung dieser Forderung setzt den zugeordneten Darlehensabschluss voraus" false,
    fact src "Gerade diese Forderung aus dem Darlehen ist rechtlich wirksam abgetreten"
      a.assignmentOfPreciselyThisLoanClaimLegallyEffective,
    fact src "Bezeichnete Pflicht betrifft die zugeordnete abgetretene Forderung am Bewertungszeitpunkt"
      a.dutyStillConcernsAssignedClaimAtEvaluation])

def assigneeDutyRule (f : Facts) (d : ContinuingDuty) (a : AssignedInformationDuty) (exception : Bool := false) : Branch String :=
  let src := assignmentSource
  let contractualException := fact src "Alter und neuer Gläubiger haben für dieses Darlehen vereinbart, dass weiterhin allein der bisherige Darlehensgeber gegenüber dem Darlehensnehmer auftritt"
    a.agreedThatOnlyOldLenderActsTowardsBorrower
  let b := branch (if exception then "earlier-lender-alone-under-agreement" else "specific-information-duty-also-binds-assignee") [src] f
    (if exception then "Aufgrund der zugeordneten Vereinbarung trifft diese Informationspflicht den neuen Forderungsinhaber nach § 493 Abs. 6 nicht."
     else "Die festgestellte Informationspflicht aus § 493 Abs. 1 bis 5 trifft auch den konkret bezeichneten neuen Forderungsinhaber.")
    (.all [d.relevant f, a.scope f, if exception then contractualException else .deny contractualException])
  { b with subject := s!"Informationspflicht zu {f.context.reference.loan} gegenüber dem Darlehensnehmer, neuer Forderungsinhaber {a.assignee}" }

private def dated (year : Std.Time.Year.Offset) (month : Std.Time.Month.Ordinal)
    (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip year month day, 0⟩

private def day := dated 2030 3
private def ref : LoanRef := ⟨"Vertrag D493", "Unternehmerische Darlehensgeberin G", "Darlehensnehmer R"⟩
private def context : ConsumerLoanScope.Context := ⟨ref, dated 2026 12 6, day 21, .concluded, .given .yes, .given .yes, .yes, .yes, .yes⟩
private def ordinary : Facts := ⟨context, .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes, .absent .yes,
  .absent .yes, ⟨none, .yes⟩, .absent .yes⟩
private def mortgage : Facts := { ordinary with
  security := .recorded ⟨ref, "Bezeichnetes Grundpfandrecht H", .groundLien, .yes⟩ }
private def old : Facts := { ordinary with context := { context with atTime := dated 2026 11 19 } }
private def send (id : String) (whenSent : Moment) (lender : Bool := true) : LoanCommunication :=
  ⟨ref, id, if lender then ref.lender else ref.borrower, if lender then ref.borrower else ref.lender,
    .occurred whenSent, .yes⟩
private def binding : LegalEndpoint := ⟨ref, "Ende der konkreten Sollzinsbindung", some (day 31), .yes⟩
private def pay : LegalEndpoint := ⟨ref, "Rechtlich festgelegte Rückzahlung", some (dated 2030 7 31), .yes⟩
private def renewalDeadline : ThreeMonthAdvance := ⟨binding.id, some (dated 2029 12 31), .yes⟩
private def fix : RenewalBasis := ⟨binding, pay, .yes, renewalDeadline⟩
private def renewalReply : NegotiationReply := ⟨send "Bereitschaft zu neuer Sollzinsbindung" (dated 2029 12 31),
  binding.id, .yes, .yes, .yes, .unknown⟩
private def endLoan : LegalEndpoint := ⟨ref, "Vertrag endet im Juni", some (dated 2030 6 15), .yes⟩
private def extensionDeadline : ThreeMonthAdvance := ⟨endLoan.id, some (day 15), .yes⟩
private def extensionReply : NegotiationReply := ⟨send "Bereitschaft zur Fortführung mit Pflichtangaben" (day 15),
  endLoan.id, .yes, .yes, .unknown, .yes⟩
private def concludedAfterReply : Facts := { ordinary with context := { context with atTime := day 17 } }
private def adjust : RateAdjustment := ⟨ref, "Konkrete Zinsanpassung Z", .occurred (day 20), .yes⟩
private def adjustmentMedium : LaterNotice := ⟨send "Unterrichtung über die Zinsanpassung Z" (day 18),
  .rateAdjustment493Three, .current, .paper, .no, .yes, .unknown⟩
private def adjustedNotice : AdjustmentNotice := ⟨adjustmentMedium, adjust.id, .yes, .yes, .yes, .yes, .yes, .unknown⟩
private def unchangedInstalmentsNotice : AdjustmentNotice := { adjustedNotice with
  numberOrDatesChange := .no
  describesApplicableNumberAndDates := .no }
private def referencePlan : ReferenceDeviation := ⟨adjust.id, .yes, .yes, .yes, .yes, ⟨.yes, .no, .unknown, .no, .unknown⟩⟩
private def forecast : AuctionDeviation := ⟨adjust.id, .occurred (day 19), send "Ankündigung der Kapitalmarktversteigerung" (day 17),
  .paper, .yes, .yes, .yes, .yes, .yes, .unknown⟩
private def legacyNotice : AdjustmentNotice := { adjustedNotice with
  documents := { adjustmentMedium with version := .oldIndefinite ⟨⟨ref, .yes⟩, .yes, .yes⟩ } }
private def forex : ForeignCurrencyLoan := ⟨ref, "USD", "EUR", .foreignCurrency503 .yes⟩
private def domesticForex : ForeignCurrencyLoan := ⟨ref, "EUR", "CHF", .residenceCurrencyWithForeignResources .yes .yes⟩
private def above : ExchangeValuation := ⟨ref, .outstandingBalance, "EUR", .occurred (day 11), 100000, 120001, .yes, .yes⟩
private def equal : ExchangeValuation := { above with valued := .occurred (day 18), amountAtCurrentExchangeRate := 120000 }
private def below : ExchangeValuation := { equal with amountAtCurrentExchangeRate := 119999 }
private def exchangeRepeat : RepeatedExchangeCheck := ⟨above, equal, .yes, .yes⟩
private def exchangeData : ExchangeNotice := ⟨send "Wechselkurshinweis" (day 12), .paper, .outstandingBalance,
  .yes, .yes, .yes, .yes, .no, .unknown, .yes, .no⟩
private def exchangeDataWithoutRight : ExchangeNotice := { exchangeData with
  includesSection503ConversionAndConditions := .no
  rightToConvertExistsAtThisNotice := .no
  correctlyExplainsNoConversionRight := .yes }
private def early : EarlyRepaymentRequest := ⟨send "Beabsichtigte vorzeitige Teilrückzahlung" (day 12) false, .yes, "Darlehensteil A"⟩
private def earlyReply : RepaymentInformation := ⟨send "Auskunft zur vorzeitigen Teilrückzahlung" (day 13), early.message.id,
  .paper, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩
private def notPermittedEarlyReply : RepaymentInformation := { earlyReply with
  admissible := .no
  statesTheCorrectPayoffAmount := .no
  compensationInScopeUnder502 := .no
  statesTheCorrectCompensationAmount := .no }
private def assignee : AssignedInformationDuty := ⟨ref, "Belegte Abtretung A", .occurred (day 10), ref.lender,
  "Neuer Forderungsinhaber N", "Teilforderung aus genau diesem Darlehen", .yes, .yes, .no⟩
private def change : ContractChange := ⟨ref, "Konkrete Vertragsänderung V", .occurred (day 20), .parties .yes, .yes⟩
private def changesMedium : LaterNotice := ⟨send "Vorabinformation zur Vertragsänderung" (day 15),
  .contractChanges493Seven, .current, .paper, .no, .yes, .unknown⟩
private def changed : ChangeNotice := ⟨changesMedium, change.id, .yes, .yes, .unknown, .yes, .yes, .yes, .yes, .unknown⟩
private def accordingToLaw : ContractChange := { change with origin := .statute "Gesetzlich bestimmte Vertragsänderung" .yes }
private def lawNotice : ChangeNotice := { changed with clearDescriptionOfPartyChange := .unknown, explainsLegalChanges := .yes }
private def rescheduled : Facts := { ordinary with
  repaymentAdjustments := .recorded ⟨ref, { ref with loan := "Ursprungsvertrag U492" },
    .occurred (dated 2024 7 11), .occurred (dated 2026 11 2), ["Zugeordneter neuer Zahlungsplan"], .replace, .yes, .yes, .yes, .yes⟩ }
private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 6900000 in
set_option maxRecDepth 8192 in
theorem rolloverAndContinuationUseDifferentEndpointsAndCurrentContents :
    (renewalInformationRule ordinary fix).supported = true ∧
    (renewalInformationGivenRule ordinary fix renewalReply).supported = true ∧
    (renewalInformationGivenRule ordinary fix { renewalReply with message := send "Späterer Zugang" (dated 2030 1 1) }).guard.established false = true ∧
    (renewalInformationRule ordinary { fix with repaymentAt := { pay with atTime := binding.atTime } }).guard.established false = true ∧
    isOpen (renewalInformationGivenRule ordinary { fix with advance := { renewalDeadline with
      isLegallyCalculatedThreeMonthBoundary := .unknown } } renewalReply) = true ∧
    (offeredRateRule ordinary fix renewalReply true).supported = true ∧
    (offeredRateRule ordinary fix { renewalReply with declaredReadiness := .no } true).guard.established false = true ∧
    (renewalInformationGivenRule concludedAfterReply fix renewalReply).guard.established false = true ∧
    (offeredRateRule concludedAfterReply fix renewalReply true).guard.established false = true ∧
    (continuationInformationGivenRule ordinary endLoan extensionDeadline extensionReply).supported = true ∧
    (continuationDetailsRule ordinary endLoan extensionReply true).supported = true ∧
    (continuationInformationGivenRule concludedAfterReply endLoan extensionDeadline extensionReply).guard.established false = true ∧
    (continuationDetailsRule concludedAfterReply endLoan extensionReply true).guard.established false = true ∧
    isOpen (continuationDetailsRule ordinary endLoan { extensionReply with includesInformationApplicableAtNoticeUnder491aOne := .unknown } true) = true := by decide

set_option maxHeartbeats 7000000 in
set_option maxRecDepth 8192 in
theorem ordinaryRateAdjustmentAndBothArticleFifteenDerogationsUseSeparateFacts :
    (adjustmentAfterNoticeRule ordinary adjust adjustedNotice).supported = true ∧
    (adjustmentAfterNoticeRule old adjust legacyNotice).supported = true ∧
    (adjustmentAfterNoticeRule ordinary adjust { adjustedNotice with describesApplicableNumberAndDates := .no }).guard.established false = true ∧
    (adjustmentAfterNoticeRule ordinary adjust unchangedInstalmentsNotice).supported = true ∧
    (referenceAdjustmentExceptionRule ordinary adjust adjustmentMedium referencePlan).supported = true ∧
    (referenceAdjustmentExceptionRule ordinary adjust adjustmentMedium { referencePlan with referenceAccess :=
      { referencePlan.referenceAccess with mobileAppOperated := .yes, mobileAppAccessibleIfOperated := .no } }).guard.established false = true ∧
    (auctionAdjustmentExceptionRule mortgage adjust adjustmentMedium forecast).supported = true ∧
    (auctionAdjustmentExceptionRule ordinary adjust adjustmentMedium forecast).guard.established false = true := by decide

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 8192 in
theorem initialExchangeCrossingAndRecurrenceTreatEqualityDifferently :
    (immediateExchangeInformationRule mortgage forex above).supported = true ∧
    (immediateExchangeInformationRule mortgage forex equal).guard.established false = true ∧
    (repeatedExchangeInformationRule mortgage forex exchangeRepeat).supported = true ∧
    (repeatedExchangeInformationRule mortgage forex { exchangeRepeat with current := below }).guard.established false = true ∧
    isOpen (repeatedExchangeInformationRule mortgage forex { exchangeRepeat with noInterveningDropBelowTwenty := .unknown }) = true ∧
    (analogousExchangeInformationRule mortgage domesticForex { above with currency := "CHF" }).supported = true ∧
    (exchangeNoticeGivenRule mortgage forex above exchangeData).supported = true ∧
    (repeatedExchangeNoticeGivenRule mortgage forex exchangeRepeat { exchangeData with communication := send "Regelmäßige Wechselkursmitteilung" (day 19) }).supported = true ∧
    (exchangeNoticeGivenRule mortgage forex above { exchangeData with includesSection503ConversionAndConditions := .no }).guard.established false = true := by decide

set_option maxHeartbeats 4700000 in
set_option maxRecDepth 8192 in
theorem analogousCurrencyWarningDoesNotImplyASection503Right :
    (analogousExchangeInformationRule mortgage domesticForex { above with currency := "CHF" }).supported = true ∧
    (exchangeNoticeGivenRule mortgage domesticForex { above with currency := "CHF" } exchangeDataWithoutRight).supported = true ∧
    (exchangeNoticeGivenRule mortgage domesticForex { above with currency := "CHF" }
      { exchangeData with rightToConvertExistsAtThisNotice := .no }).guard.established false = true ∧
    isOpen (exchangeNoticeGivenRule mortgage domesticForex { above with currency := "CHF" }
      { exchangeData with rightToConvertExistsAtThisNotice := .unknown }) = true := by decide

set_option maxHeartbeats 7300000 in
set_option maxRecDepth 8192 in
theorem earlyRepaymentDutiesAssigneeScopeAndChangeContentsRemainSeparate :
    (prepaymentInformationDutyRule mortgage early).supported = true ∧
    (prepaymentInformationGivenRule mortgage early earlyReply).supported = true ∧
    (prepaymentInformationGivenRule mortgage early { earlyReply with assumptionsDisclosedAsSuch := .no }).guard.established false = true ∧
    (prepaymentInformationGivenRule mortgage early notPermittedEarlyReply).supported = true ∧
    (assigneeDutyRule mortgage (.intendedEarlyRepayment early) assignee).supported = true ∧
    (assigneeDutyRule mortgage (.intendedEarlyRepayment early) { assignee with agreedThatOnlyOldLenderActsTowardsBorrower := .yes } true).supported = true ∧
    (assigneeDutyRule ordinary (.change change) assignee).guard.established false = true ∧
    (changeInformationGivenRule ordinary change changed).supported = true ∧
    (changeInformationGivenRule ordinary accordingToLaw lawNotice).supported = true ∧
    (changeInformationGivenRule ordinary change { changed with explainsRequiredBorrowerConsent := .no }).guard.established false = true ∧
    (changeInformationDutyRule rescheduled change).guard.established false = true := by decide

private def demo (id description : String) (f : Facts) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"VN-" ++ id, description, findings, f.context.evaluationMark, [], issues⟩

def package : Package := {
  id := "consumer-loan-subsequent-information"
  title := "Unterrichtung während des Verbraucherdarlehens und vor Änderungen (§ 493 BGB)"
  cases := [
    demo "SOLLZINSBINDUNG-ENDET-VOR-RUECKZAHLUNG" "Eine gebundene Verzinsung endet vor dem Rückzahlungstermin. Die bis dahin zugegangene Bereitschaftserklärung nennt den angebotenen Zinssatz und wahrt die rechtlich festgestellte Dreimonatsgrenze."
      ordinary [renewalInformationRule ordinary fix, renewalInformationGivenRule ordinary fix renewalReply,
        offeredRateRule ordinary fix renewalReply, offeredRateRule ordinary fix renewalReply true],
    demo "SOLLZINS-MITTEILUNG-ERST-AM-FOLGETAG" "Die feststehende letzte zulässige Zeitmarke zur Mitteilung der Anschlussbereitschaft wurde um einen Tag verfehlt."
      ordinary [renewalInformationGivenRule ordinary fix { renewalReply with message := send "Zinsmitteilung verspätet" (dated 2030 1 1) }],
    demo "SOLLZINSGRENZE-KALENDARISCH-OFFEN" "Ende der Sollzinsbindung und spätere Rückzahlung stehen fest. Der rechtlich maßgebliche letzte zulässige Informationszeitpunkt ist offen."
      ordinary [renewalInformationRule ordinary fix,
        renewalInformationGivenRule ordinary { fix with advance := { renewalDeadline with isLegallyCalculatedThreeMonthBoundary := .unknown } } renewalReply],
    demo "ANSCHLUSSMITTEILUNGEN-VOR-DEM-DARLEHENSABSCHLUSS" "Beide als Anschlussunterrichtung angebotenen Dokumente gingen schon vor dem tatsächlich belegten Abschluss des konkreten Darlehens zu."
      concludedAfterReply [renewalInformationGivenRule concludedAfterReply fix renewalReply,
        offeredRateRule concludedAfterReply fix renewalReply true,
        continuationInformationGivenRule concludedAfterReply endLoan extensionDeadline extensionReply,
        continuationDetailsRule concludedAfterReply endLoan extensionReply true],
    demo "FORTFUEHRUNG-AKTUELLE-PFLICHTANGABEN" "Vor dem feststehenden Darlehensende hat die Darlehensgeberseite die Fortführungsbereitschaft und die gerade zu diesem Zeitpunkt einschlägigen Vertragsinformationen mitgeteilt."
      ordinary [continuationInformationRule ordinary endLoan, continuationInformationGivenRule ordinary endLoan extensionDeadline extensionReply,
        continuationDetailsRule ordinary endLoan extensionReply, continuationDetailsRule ordinary endLoan extensionReply true],
    demo "FORTFUEHRUNG-PFLICHTANGABEN-OFFEN" "Ob die zu dem damaligen Zeitpunkt einschlägigen Art.-247-Angaben tatsächlich in der Fortführungsmitteilung stehen, ist ungeklärt."
      ordinary [continuationDetailsRule ordinary endLoan { extensionReply with includesInformationApplicableAtNoticeUnder491aOne := .unknown } true],
    demo "ZINSANPASSUNG-NACH-VOLLSTAENDIGER-MITTEILUNG" "Die Zinsanpassung und die rechtzeitig zugehörigen Angaben nach Art. 247 § 15 Abs. 1 sind belegt. Das Papier ist vor der vorgesehenen Wirkung zugegangen."
      ordinary [adjustmentAfterNoticeRule ordinary adjust adjustedNotice],
    demo "ZINSANPASSUNG-OHNE-ERKLAERTE-NEUE-FAELLIGKEIT" "Fälligkeit oder Anzahl der Teilzahlungen haben sich geändert. Die Anpassungsinformation enthält hierzu keine Beschreibung."
      ordinary [adjustmentAfterNoticeRule ordinary adjust { adjustedNotice with describesApplicableNumberAndDates := .no }],
    demo "UNBEFRISTETER-ALTVERTRAG-SOLLZINSMITTEILUNG" "Die Unterrichtung nach der Novelle fällt für genau dieses bestehende unbefristete Allgemein-Verbraucherdarlehen nach Art. 229 § 71 Abs. 2 in den benannten Ausnahmekanal."
      old [adjustmentAfterNoticeRule old adjust legacyNotice],
    demo "REFERENZZINS-VERTRAGLICH-ABWEICHENDE-WIRKUNG" "Für die Referenzänderung besteht eine konkrete Regelung des Wirksamkeitszeitpunkts mit regelmäßiger Pflichtinformation und gesetzlich geforderter Einsicht in den Referenzsatz."
      ordinary [referenceAdjustmentExceptionRule ordinary adjust adjustmentMedium referencePlan],
    demo "REFERENZZINS-IN-APP-NICHT-EINSEHBAR" "Der Darlehensgeber bietet eine App an, der maßgebliche Referenzzins kann dort aber ausdrücklich nicht eingesehen werden."
      ordinary [referenceAdjustmentExceptionRule ordinary adjust adjustmentMedium { referencePlan with referenceAccess :=
        { referencePlan.referenceAccess with mobileAppOperated := .yes, mobileAppAccessibleIfOperated := .no } }],
    demo "KAPITALMARKTVERSTEIGERUNG-VORHER-ANGEKUENDIGT" "Der Zinssatz wird erst in der Kapitalmarktversteigerung bestimmt. Zuvor geht die fristgerechte Erläuterung über das Verfahren und seine mögliche Wirkung zu."
      mortgage [auctionAdjustmentExceptionRule mortgage adjust adjustmentMedium forecast],
    demo "FREMDWAEHRUNG-UEBER-ZWANZIG-PROZENT" "Beim bezeichneten Immobiliardarlehen in Fremdwährung wächst der Restbetrag in der Landeswährung um mehr als 20 Prozent. Eine vollständige unverzügliche Warnung auf Papier ist erfolgt."
      mortgage [immediateExchangeInformationRule mortgage forex above, exchangeNoticeGivenRule mortgage forex above exchangeData],
    demo "FREMDWAEHRUNG-EXAKT-ZWANZIG-NOCH-KEINE-ERSTWARNUNG" "Der maßgebliche Wert ist genau 20 Prozent höher als zum Kurs bei Vertragsschluss gerechnet. Eine erstmalige Warnung wird allein dadurch nicht ausgelöst."
      mortgage [immediateExchangeInformationRule mortgage forex equal],
    demo "WIEDERHOLUNG-BEI-EXAKT-ZWANZIG" "Die Schwelle wurde bereits überschritten, und ein zwischenzeitliches Unterschreiten ist ausgeschlossen. Am fälligen Folgeintervall beträgt die Differenz genau 20 Prozent."
      mortgage [repeatedExchangeInformationRule mortgage forex exchangeRepeat,
        repeatedExchangeNoticeGivenRule mortgage forex exchangeRepeat { exchangeData with communication := send "Wechselkurshinweis im Folgeintervall" (day 19) }],
    demo "WIEDERHOLUNG-ENDET-UNTER-ZWANZIG" "Nach einer früheren Warnung liegt der belegte Wert wieder unter 20 Prozent."
      mortgage [repeatedExchangeInformationRule mortgage forex { exchangeRepeat with current := below }],
    demo "ZWISCHENZEITLICHE-UNTERSCHREITUNG-OFFEN" "Eine frühere Überschreitung und ein neuer Messwert sind erfasst. Ob dazwischen die 20-Prozent-Schwelle unterschritten wurde, ist ungeklärt."
      mortgage [repeatedExchangeInformationRule mortgage forex { exchangeRepeat with noInterveningDropBelowTwenty := .unknown }],
    demo "WOHNSITZWAEHRUNG-ANDERE-EINKOMMENSWAEHRUNG" "Das Darlehen lautet auf die Euro-Währung am EU-Wohnsitz. Zur damaligen Kreditwürdigkeitsprüfung überwogen belegt Einkommen beziehungsweise Rückzahlungsmittel in Schweizer Franken."
      mortgage [analogousExchangeInformationRule mortgage domesticForex { above with currency := "CHF" }],
    demo "ANALOGE-WARNPFLICHT-OHNE-RECHT-AUF-UMWANDLUNG" "Der im Inland abgeschlossene Eurovertrag fällt wegen der überwiegenden Einkünfte in Schweizer Franken unter die analoge Warnpflicht. Die erhaltene Mitteilung erläutert zutreffend die festgestellte fehlende Umwandlungsmöglichkeit."
      mortgage [analogousExchangeInformationRule mortgage domesticForex { above with currency := "CHF" },
        exchangeNoticeGivenRule mortgage domesticForex { above with currency := "CHF" } exchangeDataWithoutRight],
    demo "VORZEITIGE-RUECKZAHLUNG-INFORMATION-MIT-ANNAHMEN" "Für die beabsichtigte Teilrückzahlung erhält der Darlehensnehmer unverzüglich die vollständige Auskunft auf Papier. Rechtlich begründete Annahmen werden erläutert und offengelegt."
      mortgage [prepaymentInformationDutyRule mortgage early, prepaymentInformationGivenRule mortgage early earlyReply],
    demo "VORZEITIGE-RUECKZAHLUNG-UNZULAESSIG" "Die gesondert geprüfte Vorzeitigkeit ist unzulässig. Die Auskunft erläutert das und enthält keine nicht einschlägigen Betragsangaben."
      mortgage [prepaymentInformationGivenRule mortgage early notPermittedEarlyReply],
    demo "VORZEITIGE-RUECKZAHLUNG-ANNAHMEN-NICHT-OFFENGELEGT" "Der Darlehensgeber stützt sich tatsächlich auf Annahmen. Er hat diese gegenüber dem Darlehensnehmer nicht als solche offengelegt."
      mortgage [prepaymentInformationGivenRule mortgage early { earlyReply with assumptionsDisclosedAsSuch := .no }],
    demo "ABTRETUNG-NEUER-GLAEUBIGER-EBENFALLS-VERPFLICHTET" "Die konkret bezeichnete Darlehensforderung ist wirksam abgetreten. Es besteht keine Vereinbarung über den alleinigen Auftritt des bisherigen Darlehensgebers."
      mortgage [assigneeDutyRule mortgage (.intendedEarlyRepayment early) assignee],
    demo "ABTRETUNG-VEREINBARTE-ALLEINIGE-BETREUUNG-DURCH-ALTGLAEUBIGER" "Alter und neuer Gläubiger vereinbaren für dieselbe Forderung die alleinige Zuständigkeit des bisherigen Darlehensgebers gegenüber dem Darlehensnehmer."
      mortgage [assigneeDutyRule mortgage (.intendedEarlyRepayment early) { assignee with agreedThatOnlyOldLenderActsTowardsBorrower := .yes } true],
    demo "ABTRETUNG-KEINE-ERSTRECKUNG-DER-AENDERUNGSINFORMATION" "Die Darlehensforderung wurde abgetreten. Geprüft wird die davon getrennte Informationspflicht aus Absatz 7."
      ordinary [assigneeDutyRule ordinary (.change change) assignee],
    demo "GEPLANTE-AENDERUNG-MIT-ZUSTIMMUNGSERFORDERNIS" "Die Mitteilung zu derselben geplanten Änderung geht vorab auf Papier zu. Sie enthält Beschreibung, Zustimmungserfordernis, Umsetzungszeitraum, Beschwerdeoptionen, Frist und Behörde."
      ordinary [changeInformationDutyRule ordinary change, changeInformationGivenRule ordinary change changed],
    demo "AENDERUNG-AUS-GESETZESAENDERUNG" "Für die Änderung aufgrund des bezeichneten Gesetzes erläutert die frühere Mitteilung ihre konkreten Vertragsfolgen und die übrigen gesetzlich genannten Angaben."
      ordinary [changeInformationGivenRule ordinary accordingToLaw lawNotice],
    demo "ZUSTIMMUNGSERFORDERNIS-IN-AENDERUNGSANZEIGE-FEHLT" "Die Vertragsänderung bedarf der Zustimmung des Darlehensnehmers. Der Darlehensgeber erwähnt das ausdrücklich belegte Erfordernis nicht."
      ordinary [changeInformationGivenRule ordinary change { changed with explainsRequiredBorrowerConsent := .no }],
    demo "UMSCHULDUNG-AENDERUNGSINFORMATION-AUSGENOMMEN" "Bei der nachgewiesenen Umschuldung nach § 491 Abs. 5 ist § 493 Abs. 7 im konkret ausgewerteten Geltungsumfang ausgenommen."
      rescheduled [changeInformationDutyRule rescheduled change]]
}

end GermanLegalLean.BGB.ConsumerLoanSubsequentInformation
