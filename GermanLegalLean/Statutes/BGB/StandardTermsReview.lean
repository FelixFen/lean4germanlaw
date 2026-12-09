import GermanLegalLean.Statutes.BGB.StandardTerms

namespace GermanLegalLean.BGB.StandardTermsReview

abbrev unfairSource := "bgb.307.1.1.unfair-disadvantage"
abbrev claritySource := "bgb.307.1.2.transparency"
abbrev presumptionSource := "bgb.307.2.1.rebuttable-presumption"
abbrev principleSource := "bgb.307.2.1.fundamental-principles"
abbrev purposeSource := "bgb.307.2.2.threatened-contract-purpose"
abbrev deviationSource := "bgb.307.3.1.material-scope"
abbrev otherTermsSource := "bgb.307.3.2.transparency-other-terms"
abbrev listSource := "bgb.308.1.illustrative-prohibitions"
abbrev acceptanceSource := "bgb.308.1.acceptance-period"
abbrev rejectionSource := "bgb.308.1.rejection-period"
abbrev performanceSource := "bgb.308.1.performance-period"
abbrev excessiveSource := "bgb.308.1.excessive-period"
abbrev indefiniteSource := "bgb.308.1.indefinite-period"
abbrev cancellationPeriodSource := "bgb.308.1.cancellation-period-exception"
abbrev paymentSource := "bgb.308.1a.payment-period"
abbrev paymentPerformanceSource := "bgb.308.1a.thirty-days-performance"
abbrev paymentInvoiceSource := "bgb.308.1a.thirty-days-later-invoice"
abbrev inspectionSource := "bgb.308.1b.inspection-period"
abbrev approvalSource := "bgb.308.1b.acceptance-period"
abbrev inspectionDaysSource := "bgb.308.1b.fifteen-days-performance"
abbrev cureExcessiveSource := "bgb.308.2.excessive-cure-period"
abbrev cureIndefiniteSource := "bgb.308.2.indefinite-cure-period"
abbrev releaseReasonSource := "bgb.308.3.justified-reason"
abbrev releaseStatedSource := "bgb.308.3.reason-stated"
abbrev ongoingSource := "bgb.308.3.continuing-contract-exception"
abbrev changeSource := "bgb.308.4.change-reservation"
abbrev deviationReservationSource := "bgb.308.4.deviation-reservation"
abbrev tolerabilitySource := "bgb.308.4.reasonable-change"
abbrev fictionSource := "bgb.308.5.deemed-statement"
abbrev fictionTimeSource := "bgb.308.5.a.declaration-period"
abbrev fictionNoticeSource := "bgb.308.5.b.particular-notice"
abbrev deemedReceiptSource := "bgb.308.6.deemed-receipt"
abbrev liquidationSource := "bgb.308.7.ending-contract"
abbrev liquidationFeeSource := "bgb.308.7.a.excessive-compensation"
abbrev liquidationExpenseSource := "bgb.308.7.b.excessive-expense"
abbrev unavailableSource := "bgb.308.8.unavailability-reservation"
abbrev informationSource := "bgb.308.8.a.prompt-information"
abbrev repaymentSource := "bgb.308.8.b.prompt-refund"
abbrev assignmentSource := "bgb.308.9.assignment-ban"
abbrev monetarySource := "bgb.308.9.a.monetary-claim"
abbrev otherRightSource := "bgb.308.9.b.other-right"
abbrev noProtectedInterestSource := "bgb.308.9.b.aa.no-protected-interest"
abbrev balancesSource := "bgb.308.9.b.bb.overriding-interest"
abbrev paymentServicesSource := "bgb.308.9.payment-services-exception"
abbrev retirementSource := "bgb.308.9.retirement-benefit-exception"

inductive ScopeReason where
  | ordinary | consumer | singleUseConsumer | commercial | publicParty | completeVOB
  | qualifiedFinancial | utilityException | employment | excludedArea
  deriving Repr

def ScopeReason.label : ScopeReason → String
  | .ordinary => "allgemeiner Anwendungsbereich"
  | .consumer => "Verbrauchervertrag"
  | .singleUseConsumer => "vorformulierte Verbrauchereinmalbedingung"
  | .commercial => "Unternehmerverkehr"
  | .publicParty => "juristische Person des öffentlichen Rechts oder öffentlich-rechtliches Sondervermögen"
  | .completeVOB => "VOB/B insgesamt ohne inhaltliche Abweichungen"
  | .qualifiedFinancial => "qualifizierter Finanz- oder Marktvertrag"
  | .utilityException => "Sonderabnehmer oder Abwasser im Anwendungsbereich der Ausnahme"
  | .employment => "Arbeitsvertrag unter Berücksichtigung seiner Besonderheiten"
  | .excludedArea => "Sachbereich vom AGB-Abschnitt ausgenommen"

inductive ReviewFamily where
  | section307 | directPayment308 | directOther308

def ReviewFamily.label : ReviewFamily → String
  | .section307 => "§ 307"
  | .directPayment308 => "§ 308 Nr. 1a und 1b unmittelbar"
  | .directOther308 => "§ 308 Nr. 1 und 2 bis 9 unmittelbar"

/-- Ergebnis der gesonderten Bestimmung des Anwendungsbereichs nach § 310.
    Die Kanäle bleiben getrennt, insbesondere im Unternehmerverkehr. -/
structure Scope310 where
  reasons : List ScopeReason := []
  section307 : Evidence := .unknown
  directPayment308 : Evidence := .unknown
  directOther308 : Evidence := .unknown
  deriving Repr

def Scope310.applies (scope : Scope310) (family : ReviewFamily) : Guard :=
  let evidence := match family with
    | .section307 => scope.section307
    | .directPayment308 => scope.directPayment308
    | .directOther308 => scope.directOther308
  .all [
    .fact "Beurteiltes §-310-Regime bezeichnet" (if scope.reasons.isEmpty then .unknown else .yes),
    .fact s!"Gesondert belegter Anwendungsbereich für {family.label} ({String.intercalate ", " (scope.reasons.map ScopeReason.label)})"
      evidence]

inductive RelationToLaw where
  | derogates | supplements | both | neither | unknown | disputed
  deriving BEq, Repr

def RelationToLaw.assess (relation : RelationToLaw) (test : RelationToLaw → Bool) : Evidence :=
  match relation with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if test relation then .yes else .no

def RelationToLaw.material (relation : RelationToLaw) : Guard :=
  .fact "Klausel weicht von Rechtsvorschriften ab oder ergänzt sie"
    (relation.assess (· != .neither)) [deviationSource]

def RelationToLaw.derogation (relation : RelationToLaw) : Guard :=
  .fact "Klausel weicht von einer gesetzlichen Regelung ab"
    (relation.assess fun kind => kind == .derogates || kind == .both) [principleSource]

structure GeneralReview where
  unfairUnderGoodFaith : Evidence := .unknown
  unclearOrIncomprehensible : Evidence := .unknown
  unfairBecauseOfOpacity : Evidence := .unknown
  contradictsCorePrinciples : Evidence := .unknown
  restrictsEssentialRightOrDuty : Evidence := .unknown
  threatensContractPurpose : Evidence := .unknown
  principlePresumptionRebutted : Evidence := .unknown
  purposePresumptionRebutted : Evidence := .unknown
  deriving Repr

inductive OfferTiming where
  | acceptance | rejection | performance
  deriving BEq, Repr

def OfferTiming.id : OfferTiming → String
  | .acceptance => "acceptance" | .rejection => "rejection" | .performance => "performance"

def OfferTiming.source : OfferTiming → String
  | .acceptance => acceptanceSource | .rejection => rejectionSource | .performance => performanceSource

def OfferTiming.label : OfferTiming → String
  | .acceptance => "Annahme eines Angebots" | .rejection => "Ablehnung eines Angebots"
  | .performance => "Erbringung einer Leistung"

structure OfferPeriod where
  kind : OfferTiming
  reservationByTermsUser : Evidence := .unknown
  excessivelyLong : Evidence := .unknown
  insufficientlyDetermined : Evidence := .unknown
  waitForStatutoryCancellationPeriod : Evidence := .unknown
  deriving Repr

structure CalendarLength where
  days : Option Nat := none
  legallyDetermined : Evidence := .unknown
  deriving Repr

def CalendarLength.over (period : CalendarLength) (threshold : Nat) (source : String) : Guard := .all [
  .fact "Rechtlich bestimmte Dauer in Kalendertagen ab dem einschlägigen Ereignis"
    period.legallyDetermined [source],
  match period.days with
  | none => .fact "Anzahl Kalendertage der Klauselfrist" .unknown [source]
  | some days => .check s!"{days} Kalendertage sind mehr als {threshold}" (threshold < days)]

inductive PaymentAnchor where
  | performance (time : Tick) (received noLaterQualifiedInvoice : Evidence)
  | laterInvoice (performanceAt invoiceAt : Tick) (performanceReceived invoiceQualifiesAndReached : Evidence)
  | unknown | disputed
  deriving Repr

def PaymentAnchor.performanceGuard : PaymentAnchor → Guard
  | .performance time received noLater => .all [
    .fact s!"Empfang der Gegenleistung bei t={time}" received [paymentPerformanceSource],
    .fact "Ein nachfolgender qualifizierter Rechnungszugang ist ausgeschlossen" noLater [paymentPerformanceSource]]
  | .laterInvoice .. => .bottom
  | .unknown => .fact "Maßgebliches Ereignis für den Fristbeginn der Zahlung" .unknown [paymentPerformanceSource]
  | .disputed => .fact "Maßgebliches Ereignis für den Fristbeginn der Zahlung" .disputed [paymentPerformanceSource]

def PaymentAnchor.invoiceGuard : PaymentAnchor → Guard
  | .laterInvoice performanceAt invoiceAt performanceReceived invoiceReached => .all [
    .fact s!"Empfang der Gegenleistung bei t={performanceAt}" performanceReceived [paymentInvoiceSource],
    .fact s!"Rechnung oder gleichwertige Zahlungsaufstellung ging bei t={invoiceAt} dem Schuldner zu"
      invoiceReached [paymentInvoiceSource],
    if invoiceAt ≤ performanceAt && performanceReceived == .yes && invoiceReached == .yes then
      .fact "Widersprüchliche Einordnung als späterer Rechnungszugang in der Fristsituation" .disputed [paymentInvoiceSource]
    else .check "Rechnungszugang nach Empfang der Gegenleistung" (performanceAt < invoiceAt)]
  | .performance _ _ noLater => .all [
      .deny (.fact "Ein nachfolgender qualifizierter Rechnungszugang ist ausgeschlossen" noLater [paymentInvoiceSource]),
      .fact "Späterer qualifizierter Rechnungszugang als rechtlich bestimmter Fristbeginn" .unknown [paymentInvoiceSource]]
  | .unknown => .fact "Maßgebliches Ereignis für den Fristbeginn der Zahlung" .unknown [paymentInvoiceSource]
  | .disputed => .fact "Maßgebliches Ereignis für den Fristbeginn der Zahlung" .disputed [paymentInvoiceSource]

structure PaymentPeriod where
  reservesPeriodForCounterpartRemuneration : Evidence := .unknown
  unreasonable : Evidence := .unknown
  anchor : PaymentAnchor := .unknown
  length : CalendarLength := {}
  presumptionRebutted : Evidence := .unknown
  deriving Repr

inductive ReviewStep where
  | inspection | acceptance
  deriving BEq, Repr

def ReviewStep.id : ReviewStep → String
  | .inspection => "inspection" | .acceptance => "acceptance"

def ReviewStep.source : ReviewStep → String
  | .inspection => inspectionSource | .acceptance => approvalSource

def ReviewStep.label : ReviewStep → String
  | .inspection => "Überprüfung" | .acceptance => "Abnahme"

structure ReviewPeriod where
  step : ReviewStep
  postponesRemunerationUntilReview : Evidence := .unknown
  unreasonable : Evidence := .unknown
  counterperformanceReceived : Evidence := .unknown
  length : CalendarLength := {}
  presumptionRebutted : Evidence := .unknown
  deriving Repr

structure CurePeriod where
  reservesForOwnPerformance : Evidence := .unknown
  derogatesFromStatute : Evidence := .unknown
  excessivelyLong : Evidence := .unknown
  insufficientlyDetermined : Evidence := .unknown
  deriving Repr

structure ReleaseReservation where
  rightToReleaseOwnDuty : Evidence := .unknown
  objectivelyJustifiedReason : Evidence := .unknown
  reasonStatedInContract : Evidence := .unknown
  continuingContract : Evidence := .unknown
  deriving Repr

inductive ChangeKind where
  | change | deviation
  deriving BEq, Repr

def ChangeKind.id : ChangeKind → String
  | .change => "change" | .deviation => "deviation"

def ChangeKind.source : ChangeKind → String
  | .change => changeSource | .deviation => deviationReservationSource

def ChangeKind.label : ChangeKind → String
  | .change => "die versprochene Leistung ändern" | .deviation => "von der versprochenen Leistung abweichen"

structure ChangeReservation where
  kind : ChangeKind
  usersRight : Evidence := .unknown
  reasonableTakingUsersInterestsIntoAccount : Evidence := .unknown
  deriving Repr

inductive Behavior where
  | action | omission
  deriving Repr

def Behavior.label : Behavior → String
  | .action => "Vornahme" | .omission => "Unterlassung"

inductive ImputedDeclaration where
  | made | notMade
  deriving Repr

def ImputedDeclaration.label : ImputedDeclaration → String
  | .made => "als abgegeben" | .notMade => "als nicht abgegeben"

structure StatementFiction where
  behavior : Behavior
  imputation : ImputedDeclaration
  counterpartDeclarationFiction : Evidence := .unknown
  reasonableTimeForExpressDeclaration : Evidence := .unknown
  userCommitsToSpecificBeginningNotice : Evidence := .unknown
  deriving Repr

structure ReceiptFiction where
  declarationByUserTreatedAsReceived : Evidence := .unknown
  particularImportance : Evidence := .unknown
  deriving Repr

inductive Ending where
  | rescission | termination
  deriving Repr

def Ending.label : Ending → String
  | .rescission => "Rücktritt" | .termination => "Kündigung"

inductive LiquidationFeeKind where
  | useOfThing | useOfRight | servicesRendered
  deriving Repr

def LiquidationFeeKind.label : LiquidationFeeKind → String
  | .useOfThing => "Nutzung oder Gebrauch einer Sache"
  | .useOfRight => "Nutzung oder Gebrauch eines Rechts"
  | .servicesRendered => "erbrachte Leistungen"

inductive LiquidationDemand where
  | fee (kind : LiquidationFeeKind) | reimbursement
  deriving Repr

structure Liquidation where
  ending : Ending
  demand : LiquidationDemand
  usersClaimUponEnding : Evidence := .unknown
  amountExcessive : Evidence := .unknown
  deriving Repr

structure UnavailabilityReservation where
  release : ReleaseReservation
  reasonIsUnavailability : Evidence := .unknown
  userCommitsToPromptInformation : Evidence := .unknown
  userCommitsToPromptRefund : Evidence := .unknown
  deriving Repr

inductive RightKind where
  | monetaryClaim | otherRight
  deriving Repr

def RightKind.label : RightKind → String
  | .monetaryClaim => "auf Geld gerichteter Anspruch" | .otherRight => "anderes Recht"

structure AssignmentBan where
  kind : RightKind
  excludesAssignmentOfCounterpartsRightAgainstUser : Evidence := .unknown
  paymentServicesFrameworkClaim : Evidence := .unknown
  retirementBenefitUnderBetrAVG : Evidence := .unknown
  userHasProtectedInterest : Evidence := .unknown
  counterpartLegitimateInterestOutweighs : Evidence := .unknown
  deriving Repr

inductive Feature where
  | offerPeriod (judgment : OfferPeriod)
  | paymentPeriod (judgment : PaymentPeriod)
  | reviewPeriod (judgment : ReviewPeriod)
  | curePeriod (judgment : CurePeriod)
  | release (judgment : ReleaseReservation)
  | change (judgment : ChangeReservation)
  | statementFiction (judgment : StatementFiction)
  | receiptFiction (judgment : ReceiptFiction)
  | liquidation (judgment : Liquidation)
  | unavailability (judgment : UnavailabilityReservation)
  | assignmentBan (judgment : AssignmentBan)
  deriving Repr

structure Facts where
  terms : StandardTerms.Facts
  scope310 : Scope310 := {}
  relation : RelationToLaw := .unknown
  assessedReadingApplicable : Evidence := .unknown
  userIsConsumer : Evidence := .unknown
  general : GeneralReview := {}
  features : List Feature := []
  deriving Repr

inductive Effect where
  | invalid (reason : String) | exception (reason : String) | scope (description : String)
  deriving Repr

def Effect.render : Effect → String
  | .invalid reason => "Unwirksamkeit im geprüften Klauselumfang wegen " ++ reason
  | .exception reason => "Ausnahme von der bezeichneten Unwirksamkeitsregel nach " ++ reason
  | .scope description => description

def Effect.isInvalid : Effect → Bool
  | .invalid _ => true
  | _ => false

def Facts.controlledTerm (facts : Facts) : Guard := .all [
  facts.terms.base, facts.terms.ordinaryContractConclusion, facts.terms.term.portionGuard,
  facts.terms.protectedFor .contentReview, facts.terms.membership, .deny facts.terms.individualPriority,
  .fact "Befund betrifft die rechtlich maßgebliche Lesart und den bezeichneten Klauselumfang"
    facts.assessedReadingApplicable]

def Facts.ordinaryReview (facts : Facts) (family : ReviewFamily) : Guard :=
  .all [facts.controlledTerm, facts.scope310.applies family, facts.relation.material]

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect)
    (applicability qualifications : Guard) : Branch Effect :=
  ⟨id, sources, facts.terms.term.subject, effect, .all [applicability, qualifications], none⟩

def Facts.rules307 (facts : Facts) : List (Branch Effect) :=
  let ordinary := facts.ordinaryReview .section307
  let transparent := Guard.all [facts.controlledTerm, facts.scope310.applies .section307]
  let g := facts.general
  let clarity := Guard.all [
    .fact "Klausel ist nicht klar oder nicht verständlich" g.unclearOrIncomprehensible [claritySource],
    .fact "Gerade das Transparenzdefizit benachteiligt den Vertragspartner unangemessen entgegen Treu und Glauben"
      g.unfairBecauseOfOpacity [unfairSource, claritySource]]
  [facts.branch "307-material-scope" [deviationSource]
    (.scope "Inhaltskontrolle der abweichenden oder ergänzenden Bestimmung nach § 307 Abs. 3 Satz 1")
    ordinary .top,
   facts.branch "307-unfair-disadvantage" [unfairSource, deviationSource]
    (.invalid "unangemessener Benachteiligung entgegen Treu und Glauben (§ 307 Abs. 1 Satz 1)")
    ordinary (.fact "Die Klausel benachteiligt den Vertragspartner entgegen Treu und Glauben unangemessen"
      g.unfairUnderGoodFaith [unfairSource]),
   facts.branch "307-transparency" [unfairSource, claritySource, otherTermsSource]
    (.invalid "unangemessener Benachteiligung durch fehlende Transparenz (§ 307 Abs. 1 Satz 1 und 2)")
    transparent clarity,
   facts.branch "307-transparency-other-terms" [otherTermsSource]
     (.scope "Transparenzkontrolle auch für diese andere Bestimmung (§ 307 Abs. 3 Satz 2)")
     transparent (.fact "Klausel weicht weder ab noch ergänzt sie Rechtsvorschriften"
       (facts.relation.assess (· == .neither)) [otherTermsSource]),
   facts.branch "307-fundamental-principles" [unfairSource, presumptionSource, principleSource]
    (.invalid "nicht widerlegter Benachteiligung durch Abweichung von wesentlichen gesetzlichen Grundgedanken (§ 307 Abs. 2 Nr. 1)")
    ordinary (.all [facts.relation.derogation,
      .fact "Abweichung mit wesentlichen Grundgedanken der betroffenen gesetzlichen Regelung unvereinbar"
        g.contradictsCorePrinciples [principleSource],
      .deny (.fact "Die auf die Grundgedanken gestützte Zweifelsregel ist durch die Fallumstände entkräftet"
        g.principlePresumptionRebutted [presumptionSource, principleSource])]),
   facts.branch "307-contract-purpose" [unfairSource, presumptionSource, purposeSource]
    (.invalid "nicht widerlegter Benachteiligung durch Gefährdung des Vertragszwecks (§ 307 Abs. 2 Nr. 2)")
    ordinary (.all [
      .fact "Klausel beschränkt ein wesentliches Recht oder eine wesentliche Pflicht aus der Natur des Vertrags"
        g.restrictsEssentialRightOrDuty [purposeSource],
      .fact "Die Beschränkung gefährdet das Erreichen des Vertragszwecks"
        g.threatensContractPurpose [purposeSource],
      .deny (.fact "Die auf den Vertragszweck gestützte Zweifelsregel ist durch die Fallumstände entkräftet"
        g.purposePresumptionRebutted [presumptionSource, purposeSource])])]

structure FeatureContext where
  facts : Facts
  index : Nat
  family : ReviewFamily

def FeatureContext.branch (context : FeatureContext) (key : String) (sources : List String)
    (effect : Effect) (qualifications : Guard) : Branch Effect :=
  context.facts.branch s!"{key}-{context.index}" (listSource :: sources) effect
    (context.facts.ordinaryReview context.family) qualifications

def FeatureContext.invalid (context : FeatureContext) (key : String) (sources : List String)
    (reason : String) (qualifications : Guard) : Branch Effect :=
  context.branch key sources (.invalid reason) qualifications

def FeatureContext.exception (context : FeatureContext) (key : String) (sources : List String)
    (reason : String) (qualifications : Guard) : Branch Effect :=
  context.branch key sources (.exception reason) qualifications

def OfferPeriod.rules (period : OfferPeriod) (context : FeatureContext) : List (Branch Effect) :=
  let source := period.kind.source
  let base := Guard.fact s!"Vorbehalt einer Frist des Verwenders für {period.kind.label}"
    period.reservationByTermsUser [source]
  let special := match period.kind with
    | .performance => Guard.fact "Vorbehalten ist lediglich Leistung nach Ablauf der Widerrufsfrist nach § 355 Abs. 1 und 2"
        period.waitForStatutoryCancellationPeriod [cancellationPeriodSource]
    | _ => Guard.bottom
  let applicable := Guard.all [base, .deny special]
  let label := period.kind.id
  [context.invalid ("308-1-excessive-" ++ label) [source, excessiveSource]
      ("unangemessen langer Frist für " ++ period.kind.label ++ " (§ 308 Nr. 1)")
      (.all [applicable, .fact "Die vorbehaltene Frist ist unangemessen lang" period.excessivelyLong [excessiveSource]]),
   context.invalid ("308-1-indefinite-" ++ label) [source, indefiniteSource]
      ("unbestimmter Frist für " ++ period.kind.label ++ " (§ 308 Nr. 1)")
      (.all [applicable, .fact "Die vorbehaltene Frist ist nicht hinreichend bestimmt"
        period.insufficientlyDetermined [indefiniteSource]]),
   context.exception ("308-1-withdrawal-window-" ++ label) [cancellationPeriodSource]
     "§ 308 Nr. 1 für den Vorbehalt nach Ablauf der Widerrufsfrist" (.all [base, special])]

def Facts.userNotConsumer (facts : Facts) (source : String) : Guard :=
  .deny (.fact "Der Verwender ist Verbraucher" facts.userIsConsumer [source])

def PaymentPeriod.rules (period : PaymentPeriod) (context : FeatureContext) : List (Branch Effect) :=
  let base := Guard.fact "Klausel behält dem Verwender eine Zahlungszeit für die Entgeltforderung des Vertragspartners vor"
    period.reservesPeriodForCounterpartRemuneration [paymentSource]
  let presumed := fun source anchor => Guard.all [base, context.facts.userNotConsumer source,
    anchor, period.length.over 30 source,
    .deny (.fact "Fallumstände entkräften die Zweifelsregel zur Zahlungsfrist" period.presumptionRebutted [source])]
  [context.invalid "308-1a-unreasonable" [paymentSource] "unangemessen langer Zahlungsfrist (§ 308 Nr. 1a)"
    (.all [base, .fact "Vorbehaltene Zeit für Zahlung ist unangemessen lang" period.unreasonable [paymentSource]]),
   context.invalid "308-1a-performance-anchor" [paymentSource, paymentPerformanceSource]
    "nicht entkräfteter Zweifelsregel bei mehr als 30 Tagen ab Empfang der Gegenleistung (§ 308 Nr. 1a)"
    (presumed paymentPerformanceSource period.anchor.performanceGuard),
   context.invalid "308-1a-invoice-anchor" [paymentSource, paymentInvoiceSource]
    "nicht entkräfteter Zweifelsregel bei mehr als 30 Tagen ab späterem Rechnungszugang (§ 308 Nr. 1a)"
    (presumed paymentInvoiceSource period.anchor.invoiceGuard)]

def ReviewPeriod.rules (period : ReviewPeriod) (context : FeatureContext) : List (Branch Effect) :=
  let source := period.step.source
  let label := period.step.label
  let base := Guard.fact s!"Entgeltforderung des Vertragspartners erst nach {label} der Gegenleistung zu erfüllen"
    period.postponesRemunerationUntilReview [source]
  [context.invalid ("308-1b-unreasonable-" ++ period.step.id) [source]
    ("unangemessen langer Frist für " ++ label ++ " (§ 308 Nr. 1b)")
    (.all [base, .fact s!"Die Zeit für {label} ist unangemessen lang" period.unreasonable [source]]),
   context.invalid ("308-1b-fifteen-days-" ++ period.step.id) [source, inspectionDaysSource]
    (s!"nicht entkräfteter Zweifelsregel für {label} bei mehr als 15 Tagen ab Empfang der Gegenleistung (§ 308 Nr. 1b)")
    (.all [base, context.facts.userNotConsumer inspectionDaysSource,
      .fact "Empfang der Gegenleistung ist der bestimmte Fristbeginn"
        period.counterperformanceReceived [inspectionDaysSource], period.length.over 15 inspectionDaysSource,
      .deny (.fact "Fallumstände entkräften die Zweifelsregel zur Frist"
        period.presumptionRebutted [inspectionDaysSource])])]

def CurePeriod.rules (period : CurePeriod) (context : FeatureContext) : List (Branch Effect) :=
  let base := Guard.all [
    .fact "Vorbehalt einer Nachfrist für selbst zu bewirkende Leistung" period.reservesForOwnPerformance
      [cureExcessiveSource, cureIndefiniteSource],
    .fact "Nachfristvorbehalt weicht von Rechtsvorschriften ab" period.derogatesFromStatute
      [cureExcessiveSource, cureIndefiniteSource]]
  [context.invalid "308-2-excessive" [cureExcessiveSource] "unangemessen langer Nachfrist (§ 308 Nr. 2)"
    (.all [base, .fact "Nachfrist ist unangemessen lang" period.excessivelyLong [cureExcessiveSource]]),
   context.invalid "308-2-indefinite" [cureIndefiniteSource] "unbestimmter Nachfrist (§ 308 Nr. 2)"
    (.all [base, .fact "Nachfrist ist nicht hinreichend bestimmt" period.insufficientlyDetermined
      [cureIndefiniteSource]])]

def ReleaseReservation.reserved (release : ReleaseReservation) : Guard :=
  .fact "Recht des Verwenders, sich von eigener Leistungspflicht zu lösen" release.rightToReleaseOwnDuty
    [releaseReasonSource, releaseStatedSource]

def ReleaseReservation.justified (release : ReleaseReservation) : Guard :=
  .fact "Der Lösungsgrund ist sachlich gerechtfertigt" release.objectivelyJustifiedReason [releaseReasonSource]

def ReleaseReservation.stated (release : ReleaseReservation) : Guard :=
  .fact "Der Lösungsgrund ist im Vertrag angegeben" release.reasonStatedInContract [releaseStatedSource]

def ReleaseReservation.ongoing (release : ReleaseReservation) : Guard :=
  .fact "Dauerschuldverhältnis" release.continuingContract [ongoingSource]

def ReleaseReservation.allowedUnderThree (release : ReleaseReservation) : Guard :=
  .all [release.reserved, .any [release.ongoing, .all [release.justified, release.stated]]]

def ReleaseReservation.rules (release : ReleaseReservation) (context : FeatureContext) : List (Branch Effect) :=
  let regulated := Guard.all [release.reserved, .deny release.ongoing]
  [context.invalid "308-3-unjustified" [releaseReasonSource, ongoingSource]
     "Lösungsvorbehalts ohne sachlich gerechtfertigten Grund (§ 308 Nr. 3)"
     (.all [regulated, .deny release.justified]),
   context.invalid "308-3-unstated" [releaseStatedSource, ongoingSource]
     "Lösungsvorbehalts ohne vertraglich angegebenen Grund (§ 308 Nr. 3)"
     (.all [regulated, .deny release.stated]),
   context.exception "308-3-continuing" [ongoingSource] "§ 308 Nr. 3 für Dauerschuldverhältnisse"
     (.all [release.reserved, release.ongoing])]

def ChangeReservation.rules (change : ChangeReservation) (context : FeatureContext) : List (Branch Effect) :=
  let source := change.kind.source
  [context.invalid ("308-4-" ++ change.kind.id) [source, tolerabilitySource]
    "unzumutbaren Änderungs- oder Abweichungsvorbehalts (§ 308 Nr. 4)"
    (.all [.fact s!"Verwender erhält das Recht, {change.kind.label}" change.usersRight [source],
      .deny (.fact "Änderung oder Abweichung ist unter Berücksichtigung der Verwenderinteressen für den anderen Teil zumutbar"
        change.reasonableTakingUsersInterestsIntoAccount [tolerabilitySource])])]

def StatementFiction.rules (fiction : StatementFiction) (context : FeatureContext) : List (Branch Effect) :=
  let base := Guard.fact s!"Erklärung des Vertragspartners gilt bei {fiction.behavior.label} der Handlung {fiction.imputation.label}"
    fiction.counterpartDeclarationFiction [fictionSource]
  let givenTime := Guard.fact "Angemessene Frist zur Abgabe einer ausdrücklichen Erklärung eingeräumt"
    fiction.reasonableTimeForExpressDeclaration [fictionTimeSource]
  let duty := Guard.fact "Verwender verpflichtet sich zum besonderen Hinweis bei Fristbeginn auf die Bedeutung des Verhaltens"
    fiction.userCommitsToSpecificBeginningNotice [fictionNoticeSource]
  [context.invalid "308-5-missing-time" [fictionSource, fictionTimeSource]
    "Erklärungsfiktion ohne angemessene Äußerungsfrist (§ 308 Nr. 5 Buchst. a)" (.all [base, .deny givenTime]),
   context.invalid "308-5-missing-notice" [fictionSource, fictionNoticeSource]
    "Erklärungsfiktion ohne Pflicht zum besonderen Hinweis (§ 308 Nr. 5 Buchst. b)" (.all [base, .deny duty]),
   context.exception "308-5-conditions-met" [fictionSource, fictionTimeSource, fictionNoticeSource]
    "§ 308 Nr. 5 bei angemessener Äußerungsfrist und besonderer Hinweispflicht" (.all [base, givenTime, duty])]

def ReceiptFiction.rules (fiction : ReceiptFiction) (context : FeatureContext) : List (Branch Effect) :=
  [context.invalid "308-6-deemed-receipt" [deemedReceiptSource] "Zugangsfiktion für eine Erklärung von besonderer Bedeutung (§ 308 Nr. 6)"
    (.all [.fact "Erklärung des Verwenders gilt dem Vertragspartner als zugegangen"
        fiction.declarationByUserTreatedAsReceived [deemedReceiptSource],
      .fact "Erklärung ist von besonderer Bedeutung" fiction.particularImportance [deemedReceiptSource]])]

def Liquidation.rules (liquidation : Liquidation) (context : FeatureContext) : List (Branch Effect) :=
  let base := Guard.fact s!"Klausel räumt Verwender bei {liquidation.ending.label} einer Vertragspartei einen Anspruch ein"
    liquidation.usersClaimUponEnding [liquidationSource]
  match liquidation.demand with
  | .fee kind =>
    [context.invalid "308-7-compensation" [liquidationSource, liquidationFeeSource]
      ("unangemessen hoher Vergütung für " ++ kind.label ++ " (§ 308 Nr. 7 Buchst. a)")
      (.all [base, .fact "Vergütung ist unangemessen hoch" liquidation.amountExcessive [liquidationFeeSource]])]
  | .reimbursement =>
    [context.invalid "308-7-expenses" [liquidationSource, liquidationExpenseSource]
      "unangemessen hohen Ersatzes von Aufwendungen (§ 308 Nr. 7 Buchst. b)"
      (.all [base, .fact "Aufwendungsersatz ist unangemessen hoch" liquidation.amountExcessive [liquidationExpenseSource]])]

def UnavailabilityReservation.rules (reservation : UnavailabilityReservation) (context : FeatureContext) : List (Branch Effect) :=
  let base := Guard.all [reservation.release.allowedUnderThree,
    .fact "Vorbehalt löst eigene Erfüllungspflicht bei Nichtverfügbarkeit der Leistung"
      reservation.reasonIsUnavailability [unavailableSource]]
  let information := Guard.fact "Klausel verpflichtet zu unverzüglicher Information des Vertragspartners"
    reservation.userCommitsToPromptInformation [informationSource]
  let repayment := Guard.fact "Klausel verpflichtet zur unverzüglichen Erstattung von Gegenleistungen"
    reservation.userCommitsToPromptRefund [repaymentSource]
  reservation.release.rules context ++
  [context.invalid "308-8-no-information" [unavailableSource, informationSource]
    "Nichtverfügbarkeitsvorbehalts ohne Pflicht zur unverzüglichen Information (§ 308 Nr. 8 Buchst. a)"
    (.all [base, .deny information]),
   context.invalid "308-8-no-refund" [unavailableSource, repaymentSource]
    "Nichtverfügbarkeitsvorbehalts ohne Pflicht zur unverzüglichen Erstattung (§ 308 Nr. 8 Buchst. b)"
    (.all [base, .deny repayment]),
   context.exception "308-8-obligations-covered" [unavailableSource, informationSource, repaymentSource]
    "§ 308 Nr. 8 bei vertraglicher Pflicht zu unverzüglicher Information und Erstattung"
    (.all [base, information, repayment])]

def AssignmentBan.rules (ban : AssignmentBan) (context : FeatureContext) : List (Branch Effect) :=
  let base := Guard.fact s!"Ausschluss der Abtretbarkeit für {ban.kind.label} des Vertragspartners gegen den Verwender"
    ban.excludesAssignmentOfCounterpartsRightAgainstUser [assignmentSource]
  let retirement := Guard.fact "Anspruch auf Versorgungsleistung im Sinne des Betriebsrentengesetzes"
    ban.retirementBenefitUnderBetrAVG [retirementSource]
  let pensionException := context.exception "308-9-retirement" [assignmentSource, retirementSource]
    "§ 308 Nr. 9 für Versorgungsleistungen nach BetrAVG" (.all [base, retirement])
  pensionException :: match ban.kind with
  | .monetaryClaim =>
    let framework := Guard.fact "Anspruch aus einem Zahlungsdiensterahmenvertrag"
      ban.paymentServicesFrameworkClaim [paymentServicesSource]
    [context.invalid "308-9-monetary" [assignmentSource, monetarySource]
      "Abtretungsausschlusses für einen auf Geld gerichteten Anspruch (§ 308 Nr. 9 Buchst. a)"
      (.all [base, .deny retirement, .deny framework]),
     context.exception "308-9-payment-services" [monetarySource, paymentServicesSource]
      "§ 308 Nr. 9 Buchst. a für Ansprüche aus Zahlungsdiensterahmenverträgen" (.all [base, framework])]
  | .otherRight =>
    let ordinary := Guard.all [base, .deny retirement]
    let userInterest := Guard.fact "Beim Verwender besteht ein schützenswertes Interesse am Ausschluss"
      ban.userHasProtectedInterest [noProtectedInterestSource, balancesSource]
    [context.invalid "308-9-other-no-interest" [assignmentSource, otherRightSource, noProtectedInterestSource]
      "Abtretungsausschlusses für anderes Recht ohne schützenswertes Verwenderinteresse (§ 308 Nr. 9 Buchst. b Doppelbuchst. aa)"
      (.all [ordinary, .deny userInterest]),
     context.invalid "308-9-other-overriding-interest" [assignmentSource, otherRightSource, balancesSource]
      "Abtretungsausschlusses für anderes Recht bei überwiegenden berechtigten Belangen des Vertragspartners (§ 308 Nr. 9 Buchst. b Doppelbuchst. bb)"
      (.all [ordinary, userInterest,
        .fact "Berechtigte Belange des Vertragspartners an Abtretbarkeit überwiegen das schützenswerte Verwenderinteresse"
          ban.counterpartLegitimateInterestOutweighs [balancesSource]])]

def Feature.rules (feature : Feature) (facts : Facts) (index : Nat) : List (Branch Effect) :=
  let ordinary := FeatureContext.mk facts index .directOther308
  let payment := FeatureContext.mk facts index .directPayment308
  match feature with
  | .offerPeriod period => period.rules ordinary
  | .paymentPeriod period => period.rules payment
  | .reviewPeriod period => period.rules payment
  | .curePeriod period => period.rules ordinary
  | .release reservation => reservation.rules ordinary
  | .change reservation => reservation.rules ordinary
  | .statementFiction fiction => fiction.rules ordinary
  | .receiptFiction fiction => fiction.rules ordinary
  | .liquidation judgment => judgment.rules ordinary
  | .unavailability reservation => reservation.rules ordinary
  | .assignmentBan ban => ban.rules ordinary

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.rules307 ++ facts.features.zipIdx.flatMap (fun (feature, index) => feature.rules facts index)

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

def Facts.anyInvalidity (facts : Facts) : Bool :=
  facts.rules.any fun rule => rule.outcome.isInvalid && rule.supported

/-- Die Übergabe benutzt nur gestützte Unwirksamkeitsbefunde. Eine bereits
    belegte Gegenbeurteilung wird nicht durch Überschreiben aufgelöst. -/
def Facts.assessedInvalidity (facts : Facts) : Option StandardTerms.ContentReview :=
  match facts.terms.content.invalidUnderApplicableRule with
  | .no | .disputed => none
  | .unknown | .yes => if facts.anyInvalidity then some ⟨.yes, .yes⟩ else none

def Facts.linkedTerms (facts : Facts) : Option StandardTerms.Facts :=
  facts.assessedInvalidity.map (fun content => { facts.terms with content })

theorem ordinary_review_requires_derogating_or_supplementing_clause
    (facts : Facts) (family : ReviewFamily) (unchanged : facts.relation = .neither) :
    (facts.ordinaryReview family).established = false := by
  have neither : (RelationToLaw.neither != RelationToLaw.neither) = false := by decide
  simp [Facts.ordinaryReview, RelationToLaw.material, RelationToLaw.assess,
    unchanged, Guard.all, Guard.fact, Guard.established, neither]

theorem no_transfer_without_supported_invalidity (facts : Facts) (unfounded : facts.anyInvalidity = false) :
    facts.assessedInvalidity = none := by
  unfold Facts.assessedInvalidity
  rw [unfounded]
  cases facts.terms.content.invalidUnderApplicableRule <;> rfl

namespace Examples

def fullScope : Scope310 := ⟨[.ordinary], .yes, .yes, .yes⟩
def tradeScope : Scope310 := ⟨[.commercial], .yes, .yes, .no⟩
def vobScope : Scope310 := ⟨[.commercial, .completeVOB], .no, .no, .no⟩

def cleanerTerms : StandardTerms.Facts := { StandardTerms.Examples.base with asOf := 30, content := {} }

def noGeneralDefect : GeneralReview := {
  unfairUnderGoodFaith := .no
  unclearOrIncomprehensible := .no
  unfairBecauseOfOpacity := .no
  contradictsCorePrinciples := .no
  restrictsEssentialRightOrDuty := .no
  threatensContractPurpose := .no }

def standard : Facts := {
  terms := cleanerTerms
  scope310 := fullScope
  relation := .derogates
  assessedReadingApplicable := .yes
  userIsConsumer := .no
  general := noGeneralDefect }

def unfair : Facts := { standard with general := { noGeneralDefect with unfairUnderGoodFaith := .yes } }

def opacity : Facts := {
  standard with
  relation := .neither
  general := { noGeneralDefect with unclearOrIncomprehensible := .yes, unfairBecauseOfOpacity := .yes } }

def opacityCausalityOpen : Facts := { opacity with general := { opacity.general with unfairBecauseOfOpacity := .unknown } }
def neitherWithMaterialAllegation : Facts := { unfair with relation := .neither }

def corePrinciple (rebutted : Evidence) : Facts := { standard with general := {
  noGeneralDefect with contradictsCorePrinciples := .yes, principlePresumptionRebutted := rebutted } }

def endangeredPurpose : Facts := {
  standard with
  relation := .supplements
  general := {
    noGeneralDefect with
    restrictsEssentialRightOrDuty := .yes
    threatensContractPurpose := .yes
    purposePresumptionRebutted := .no } }

def noPurposeDanger : Facts := { endangeredPurpose with general := {
  endangeredPurpose.general with threatensContractPurpose := .no } }

def surpriseBeforeReview : Facts := { unfair with terms := { cleanerTerms with surprise := ⟨.yes, .yes⟩ } }
def individualBeforeReview : Facts := { unfair with terms := { cleanerTerms with
  individual := StandardTerms.Examples.recorded StandardTerms.Examples.differentAgreement } }
def alreadyOpposed : Facts := { unfair with terms := { cleanerTerms with content := ⟨.yes, .no⟩ } }
def singleUseControl : Facts := {
  unfair with
  terms := { StandardTerms.Examples.oneUseConsumer with asOf := 30, content := {} }
  scope310 := { fullScope with reasons := [.singleUseConsumer] } }

def one (feature : Feature) : Facts := { standard with features := [feature] }

def offer (kind : OfferTiming) (tooLong indefinite exception : Evidence) : Facts :=
  one (.offerPeriod ⟨kind, .yes, tooLong, indefinite, exception⟩)

def paymentAnchor : PaymentAnchor := .performance 12 .yes .yes

def laterInvoice : PaymentAnchor := .laterInvoice 12 20 .yes .yes

def payment (anchor : PaymentAnchor) (days : Nat) (rebutted : Evidence) : Facts :=
  one (.paymentPeriod ⟨.yes, .no, anchor, ⟨some days, .yes⟩, rebutted⟩)

def paymentDirect : Facts := { (one (.paymentPeriod ⟨.yes, .yes, .unknown, {}, .unknown⟩)) with
  userIsConsumer := .yes }

def paymentUserConsumer : Facts := { (payment paymentAnchor 31 .no) with userIsConsumer := .yes }

def paymentInTrade : Facts := { (payment paymentAnchor 32 .no) with scope310 := tradeScope }

def review (step : ReviewStep) (days : Nat) (received rebutted : Evidence) : Facts :=
  one (.reviewPeriod ⟨step, .yes, .no, received, ⟨some days, .yes⟩, rebutted⟩)

def directReview : Facts := one (.reviewPeriod ⟨.acceptance, .yes, .yes, .unknown, {}, .unknown⟩)

def vobReview : Facts := {
  (review .acceptance 17 .yes .no) with
  scope310 := vobScope
  general := { noGeneralDefect with unfairUnderGoodFaith := .yes } }

def directCure (long vague : Evidence) : Facts := one (.curePeriod ⟨.yes, .yes, long, vague⟩)

def release (justified stated ongoing : Evidence) : Facts := one (.release ⟨.yes, justified, stated, ongoing⟩)

def change (kind : ChangeKind) (reasonable : Evidence) : Facts := one (.change ⟨kind, .yes, reasonable⟩)

def fiction (behavior : Behavior) (imputation : ImputedDeclaration) (time notice : Evidence) : Facts :=
  one (.statementFiction ⟨behavior, imputation, .yes, time, notice⟩)

def receipt (important : Evidence) : Facts := one (.receiptFiction ⟨.yes, important⟩)

def receiptInTrade : Facts := {
  (receipt .yes) with
  scope310 := tradeScope
  general := { noGeneralDefect with unfairUnderGoodFaith := .yes } }

def unknownScope : Facts := { (receipt .yes) with scope310 := ⟨[.qualifiedFinancial], .unknown, .unknown, .unknown⟩ }

def liquidation (ending : Ending) (demand : LiquidationDemand) (excessive : Evidence) : Facts :=
  one (.liquidation ⟨ending, demand, .yes, excessive⟩)

def unavailability (reason given continuing prompt refund : Evidence) : Facts :=
  one (.unavailability ⟨⟨.yes, reason, given, continuing⟩, .yes, prompt, refund⟩)

def assignmentBan (kind : RightKind) (framework pension protection outweighing : Evidence) : Facts :=
  one (.assignmentBan ⟨kind, .yes, framework, pension, protection, outweighing⟩)

end Examples

open Examples in
theorem material_scope_presumptions_and_transparency :
    unfair.hasFinding "307-unfair-disadvantage" = true ∧
    opacity.hasFinding "307-transparency-other-terms" = true ∧
    opacity.hasFinding "307-transparency" = true ∧
    opacity.hasFinding "307-material-scope" = false ∧
    neitherWithMaterialAllegation.hasFinding "307-unfair-disadvantage" = false ∧
    opacityCausalityOpen.openFinding "307-transparency" = true ∧
    (corePrinciple .no).hasFinding "307-fundamental-principles" = true ∧
    (corePrinciple .yes).hasFinding "307-fundamental-principles" = false ∧
    (corePrinciple .unknown).openFinding "307-fundamental-principles" = true ∧
    endangeredPurpose.hasFinding "307-contract-purpose" = true ∧
    noPurposeDanger.hasFinding "307-contract-purpose" = false := by decide

open Examples in
theorem review_and_transfer_depend_on_inclusion :
    unfair.linkedTerms.any (·.hasEffect .contractSurvives) = true ∧
    surpriseBeforeReview.anyInvalidity = false ∧
    individualBeforeReview.anyInvalidity = false ∧
    alreadyOpposed.anyInvalidity = true ∧ alreadyOpposed.assessedInvalidity.isNone = true := by decide

open Examples in
theorem qualified_offer_period_and_withdrawal_exception :
    (offer .acceptance .yes .no .no).hasFinding "308-1-excessive-acceptance-0" = true ∧
    (offer .rejection .no .yes .yes).hasFinding "308-1-indefinite-rejection-0" = true ∧
    (offer .performance .yes .no .no).hasFinding "308-1-excessive-performance-0" = true ∧
    (offer .performance .yes .no .yes).hasFinding "308-1-withdrawal-window-performance-0" = true ∧
    (offer .performance .yes .no .yes).anyInvalidity = false ∧
    (offer .performance .yes .no .unknown).openFinding "308-1-excessive-performance-0" = true := by decide

open Examples in
theorem payment_period_threshold_and_anchors :
    paymentDirect.hasFinding "308-1a-unreasonable-0" = true ∧
    (payment paymentAnchor 30 .no).anyInvalidity = false ∧
    (payment paymentAnchor 31 .no).hasFinding "308-1a-performance-anchor-0" = true ∧
    (payment laterInvoice 31 .no).hasFinding "308-1a-invoice-anchor-0" = true ∧
    (payment laterInvoice 31 .no).hasFinding "308-1a-performance-anchor-0" = false ∧
    (payment (.laterInvoice 12 10 .yes .yes) 31 .no).anyInvalidity = false ∧
    (payment paymentAnchor 31 .yes).anyInvalidity = false ∧
    (payment paymentAnchor 31 .unknown).openFinding "308-1a-performance-anchor-0" = true ∧
    paymentUserConsumer.anyInvalidity = false := by decide

open Examples in
theorem inspection_and_acceptance_periods :
    (review .inspection 15 .yes .no).anyInvalidity = false ∧
    (review .inspection 16 .yes .no).hasFinding "308-1b-fifteen-days-inspection-0" = true ∧
    (review .acceptance 16 .yes .no).hasFinding "308-1b-fifteen-days-acceptance-0" = true ∧
    (review .acceptance 16 .unknown .no).openFinding "308-1b-fifteen-days-acceptance-0" = true ∧
    directReview.hasFinding "308-1b-unreasonable-acceptance-0" = true := by decide

open Examples in
theorem section_310_channels_are_separate :
    receiptInTrade.hasFinding "308-6-deemed-receipt-0" = false ∧
    receiptInTrade.hasFinding "307-unfair-disadvantage" = true ∧
    paymentInTrade.hasFinding "308-1a-performance-anchor-0" = true ∧
    vobReview.anyInvalidity = false ∧ unknownScope.openFinding "308-6-deemed-receipt-0" = true ∧
    singleUseControl.hasFinding "307-unfair-disadvantage" = true := by decide

open Examples in
theorem cure_release_and_change_rules :
    (directCure .yes .yes).hasFinding "308-2-excessive-0" = true ∧
    (directCure .yes .yes).hasFinding "308-2-indefinite-0" = true ∧
    (directCure .no .no).anyInvalidity = false ∧
    (release .no .yes .no).hasFinding "308-3-unjustified-0" = true ∧
    (release .yes .no .no).hasFinding "308-3-unstated-0" = true ∧
    (release .no .no .yes).hasFinding "308-3-continuing-0" = true ∧
    (release .no .no .yes).anyInvalidity = false ∧
    (change .change .no).hasFinding "308-4-change-0" = true ∧
    (change .deviation .no).hasFinding "308-4-deviation-0" = true ∧
    (change .deviation .yes).anyInvalidity = false := by decide

open Examples in
theorem declaration_and_receipt_fictions :
    (fiction .action .notMade .no .yes).hasFinding "308-5-missing-time-0" = true ∧
    (fiction .omission .made .yes .no).hasFinding "308-5-missing-notice-0" = true ∧
    (fiction .omission .made .yes .yes).hasFinding "308-5-conditions-met-0" = true ∧
    (fiction .omission .made .yes .yes).anyInvalidity = false ∧
    (fiction .action .made .yes .unknown).openFinding "308-5-missing-notice-0" = true ∧
    (receipt .yes).hasFinding "308-6-deemed-receipt-0" = true ∧
    (receipt .unknown).openFinding "308-6-deemed-receipt-0" = true := by decide

open Examples in
theorem settlement_and_unavailability_rules :
    (liquidation .rescission (.fee .useOfThing) .yes).hasFinding "308-7-compensation-0" = true ∧
    (liquidation .termination (.fee .useOfRight) .yes).hasFinding "308-7-compensation-0" = true ∧
    (liquidation .termination (.fee .servicesRendered) .yes).hasFinding "308-7-compensation-0" = true ∧
    (liquidation .termination .reimbursement .yes).hasFinding "308-7-expenses-0" = true ∧
    (liquidation .termination .reimbursement .no).anyInvalidity = false ∧
    (unavailability .yes .yes .no .no .yes).hasFinding "308-8-no-information-0" = true ∧
    (unavailability .yes .yes .no .yes .no).hasFinding "308-8-no-refund-0" = true ∧
    (unavailability .yes .yes .no .yes .yes).hasFinding "308-8-obligations-covered-0" = true ∧
    (unavailability .yes .no .no .yes .no).hasFinding "308-3-unstated-0" = true ∧
    (unavailability .yes .no .no .yes .no).hasFinding "308-8-no-refund-0" = false := by decide

open Examples in
theorem assignment_ban_and_exceptions :
    (assignmentBan .monetaryClaim .no .no .yes .no).hasFinding "308-9-monetary-0" = true ∧
    (assignmentBan .monetaryClaim .yes .no .no .no).hasFinding "308-9-payment-services-0" = true ∧
    (assignmentBan .monetaryClaim .yes .no .no .no).anyInvalidity = false ∧
    (assignmentBan .otherRight .yes .no .no .no).hasFinding "308-9-other-no-interest-0" = true ∧
    (assignmentBan .otherRight .no .no .yes .yes).hasFinding "308-9-other-overriding-interest-0" = true ∧
    (assignmentBan .otherRight .no .no .yes .no).anyInvalidity = false ∧
    (assignmentBan .monetaryClaim .no .yes .no .no).hasFinding "308-9-retirement-0" = true ∧
    (assignmentBan .otherRight .no .yes .no .yes).anyInvalidity = false ∧
    (assignmentBan .monetaryClaim .no .unknown .no .no).openFinding "308-9-monetary-0" = true := by decide

private def exampleCase (id description : String) (facts : Facts) (link : Bool := false)
    (issues : List String := []) : PackageCase :=
  let findings := facts.rules.map (Branch.map Effect.render)
  let linked := if link then facts.linkedTerms.toList.flatMap (fun terms =>
    terms.repairRules.map (Branch.map StandardTerms.Effect.render)) else []
  let conflict := if facts.anyInvalidity && facts.terms.content.invalidUnderApplicableRule == .no then
    [Premise.mk "Widerspruch zwischen gestütztem Unwirksamkeitsbefund und vorliegender Gegenbeurteilung"
      .disputed .casePremise []] else []
  { id, description, findings := findings ++ linked, asOf := some facts.terms.asOf,
    premises := conflict, issues }

open Examples in
def package : Package := {
  id := "standard-terms-review"
  title := "AGB-Inhaltskontrolle und Klauselverbote mit Wertungsmöglichkeit (§§ 307–308 BGB)"
  cases := [
    exampleCase "GR-unfair" "Eine einbezogene Abweichung benachteiligt den Vertragspartner nach bewerteten Umständen unangemessen entgegen Treu und Glauben." unfair true,
    exampleCase "GR-main-term-opacity" "Eine Klausel ohne Abweichung oder Ergänzung von Rechtsvorschriften ist intransparent. Gerade daraus ergibt sich nach Fallbewertung eine unangemessene Benachteiligung." opacity,
    exampleCase "GR-main-term-general-inapplicable" "Eine Bestimmung ohne Abweichung oder Ergänzung wird zur materiellen Inhaltskontrolle vorgelegt. Ein eigener Transparenzmangel ist ausgeschlossen." neitherWithMaterialAllegation,
    exampleCase "GR-opacity-causation-open" "Die Klausel ist unklar. Ob gerade das Transparenzdefizit zu einer unangemessenen Benachteiligung führt, bleibt offen." opacityCausalityOpen,
    exampleCase "GR-core-principle" "Die Abweichung verletzt einen wesentlichen Grundgedanken der betroffenen gesetzlichen Regelung. Eine Entkräftung der Zweifelsregel ist ausgeschlossen." (corePrinciple .no),
    exampleCase "GR-core-principle-rebutted" "Fallumstände entkräften die Zweifelsregel trotz der Abweichung vom Regelungsgedanken." (corePrinciple .yes),
    exampleCase "GR-core-principle-open" "Ob die auf dem wesentlichen Grundgedanken beruhende Zweifelsregel entkräftet ist, ist offen." (corePrinciple .unknown),
    exampleCase "GR-contract-purpose" "Die Klausel beschränkt ein wesentliches Recht aus der Natur des Vertrags und gefährdet seinen Zweck." endangeredPurpose,
    exampleCase "GR-contract-purpose-not-threatened" "Die Einschränkung eines wesentlichen Rechts gefährdet den Vertragszweck im Fall nicht." noPurposeDanger,
    exampleCase "GR-surprise-before-review" "Eine überraschende Klausel scheidet nach § 305c Abs. 1 bereits bei der Einbeziehung aus." surpriseBeforeReview,
    exampleCase "GR-individual-before-review" "Eine Individualabrede hat auf derselben Frage Vorrang vor der Klausel." individualBeforeReview,
    exampleCase "GR-consumer-single-use" "Bei einer vorformulierten, einbezogenen Verbrauchereinmalbedingung ist die Öffnung nach § 310 Abs. 3 Nr. 2 gesondert festgestellt." singleUseControl,
    exampleCase "GR-contradictory-control" "Dem nach § 307 gestützten Unwirksamkeitsbefund steht eine ausdrücklich gegenteilige Beurteilung im Einbeziehungsdossier gegenüber." alreadyOpposed true,
    exampleCase "GR-acceptance-too-long" "Der Verwender behält sich eine unangemessen lange Annahmefrist vor." (offer .acceptance .yes .no .no),
    exampleCase "GR-rejection-indefinite" "Der Verwender behält sich eine nicht hinreichend bestimmte Frist für die Ablehnung eines Angebots vor." (offer .rejection .no .yes .yes),
    exampleCase "GR-performance-too-long" "Die vorbehaltene Leistungsfrist ist unangemessen lang. Eine einschlägige Bindung an die Widerrufsfrist ist ausgeschlossen." (offer .performance .yes .no .no),
    exampleCase "GR-performance-withdrawal-period" "Die Klausel behält lediglich die Leistung nach Ablauf der Widerrufsfrist nach § 355 Abs. 1 und 2 vor." (offer .performance .yes .no .yes),
    exampleCase "GR-withdrawal-period-open" "Die Frist wäre unangemessen lang. Ob der Vorbehalt lediglich die gesetzliche Widerrufsfrist erfasst, ist offen." (offer .performance .yes .no .unknown),
    exampleCase "GR-payment-unreasonable" "Auch ohne abschließend bezifferte Frist ist eine unangemessen lange Zahlungszeit für die Entgeltforderung festgestellt." paymentDirect,
    exampleCase "GR-payment-at-thirty" "Die maßgebliche Zahlungsfrist ab Empfang der Gegenleistung beträgt genau 30 Kalendertage." (payment paymentAnchor 30 .no),
    exampleCase "GR-payment-after-performance" "Der nicht als Verbraucher handelnde Verwender beansprucht 31 Kalendertage nach Empfang der Gegenleistung. Eine spätere qualifizierende Rechnung ist ausgeräumt." (payment paymentAnchor 31 .no),
    exampleCase "GR-payment-after-invoice" "Die Rechnung geht erst nach der Gegenleistung zu. Die maßgebliche Frist ab dem späteren Zugang beträgt 31 Kalendertage." (payment laterInvoice 31 .no),
    exampleCase "GR-payment-not-later-invoice" "Der angegebene Rechnungszugang bei t=10 liegt vor dem Empfang der Gegenleistung bei t=12. Der untersuchte Befund setzt einen späteren Zugang voraus." (payment (.laterInvoice 12 10 .yes .yes) 31 .no),
    exampleCase "GR-payment-rebutted" "Die Umstände entkräften die Zweifelsregel zur Zahlungsfrist trotz 31 Kalendertagen ab Empfang." (payment paymentAnchor 31 .yes),
    exampleCase "GR-payment-rebuttal-open" "Ob die Zweifelsregel zur Zahlungsfrist entkräftet ist, bleibt offen." (payment paymentAnchor 31 .unknown),
    exampleCase "GR-payment-user-is-consumer" "Der Verwender ist Verbraucher. Vorgesehen sind 31 Kalendertage ab Empfang der Gegenleistung." paymentUserConsumer,
    exampleCase "GR-payment-b2b" "Für die Zahlungsfrist nach § 308 Nr. 1a ist im gegebenen Unternehmerverkehr unmittelbare Kontrolle festgestellt." paymentInTrade,
    exampleCase "GR-inspection-at-fifteen" "Überprüfung ist Voraussetzung der Zahlung. Die maßgebliche Frist beträgt genau 15 Kalendertage." (review .inspection 15 .yes .no),
    exampleCase "GR-inspection-after-fifteen" "Für die vor Zahlung durchzuführende Überprüfung werden 16 Kalendertage nach Empfang der Gegenleistung vorbehalten." (review .inspection 16 .yes .no),
    exampleCase "GR-acceptance-after-fifteen" "Für die vor Zahlung vorzunehmende Abnahme werden 16 Kalendertage nach Empfang der Gegenleistung vorbehalten." (review .acceptance 16 .yes .no),
    exampleCase "GR-acceptance-anchor-open" "Die rechtlich maßgebliche Zuordnung des Beginns zur empfangenen Gegenleistung bleibt offen." (review .acceptance 16 .unknown .no),
    exampleCase "GR-review-unreasonable" "Die zur Abnahme der Gegenleistung vorbehaltene Zeit wird im konkreten Fall als unangemessen lang beurteilt." directReview,
    exampleCase "GR-vob-exception" "Der Fall setzt das VOB/B-Privileg nach § 310 Abs. 1 ausdrücklich voraus. Weder § 307 noch die Fristprüfung nach § 308 Nr. 1b ist unmittelbar eröffnet." vobReview,
    exampleCase "GR-cure-long-vague" "Abweichend vom Gesetz behält sich der Verwender eine unangemessen lange und unbestimmte Nachfrist für seine eigene Leistung vor." (directCure .yes .yes),
    exampleCase "GR-cure-appropriate" "Die Nachfrist ist als hinreichend bestimmt und angemessen beurteilt." (directCure .no .no),
    exampleCase "GR-release-unjustified" "Der im Vertrag genannte Lösungsgrund ist sachlich nicht gerechtfertigt." (release .no .yes .no),
    exampleCase "GR-release-unstated" "Ein sachlich gerechtfertigter Lösungsgrund wäre vorhanden. Der Vorbehalt nennt ihn im Vertrag nicht." (release .yes .no .no),
    exampleCase "GR-release-continuous" "Der Lösungsvorbehalt betrifft ein Dauerschuldverhältnis." (release .no .no .yes),
    exampleCase "GR-change-unreasonable" "Die Änderung der versprochenen Leistung ist für den Vertragspartner unter Abwägung unzumutbar." (change .change .no),
    exampleCase "GR-deviation-unreasonable" "Die vorbehaltene Abweichung von der Leistung ist auch nach Würdigung der Verwenderinteressen unzumutbar." (change .deviation .no),
    exampleCase "GR-deviation-reasonable" "Der abgewogene Abweichungsvorbehalt ist für den Vertragspartner zumutbar." (change .deviation .yes),
    exampleCase "GR-fiction-no-time" "Auf eine Handlung folgt fingierte Nichtabgabe. Eine angemessene Zeit für die ausdrückliche Erklärung ist nicht eingeräumt." (fiction .action .notMade .no .yes),
    exampleCase "GR-fiction-no-notice" "Bei Unterlassen gilt eine Erklärung als abgegeben. Die Zeit ist hinreichend, die besondere Hinweispflicht fehlt." (fiction .omission .made .yes .no),
    exampleCase "GR-fiction-exception" "Die Frist ist angemessen und der Verwender verpflichtet sich zum besonderen Hinweis bei Fristbeginn." (fiction .omission .made .yes .yes),
    exampleCase "GR-fiction-notice-open" "Es bleibt offen, ob die Klausel den besonderen Hinweis bei Fristbeginn verbindlich macht." (fiction .action .made .yes .unknown),
    exampleCase "GR-deemed-receipt" "Die Erklärung des Verwenders hat besondere Bedeutung und soll nach der Klausel als zugegangen gelten." (receipt .yes),
    exampleCase "GR-receipt-importance-open" "Ob die fingiert zugehende Erklärung von besonderer Bedeutung ist, bleibt offen." (receipt .unknown),
    exampleCase "GR-receipt-b2b" "Für diesen Unternehmervertrag ist die unmittelbare Prüfung nach § 308 Nr. 6 ausgeschlossen. Ein eigener Benachteiligungsbefund nach § 307 ist belegt." receiptInTrade,
    exampleCase "GR-control-scope-open" "Die besondere Reichweite des § 310 im geprüften Finanzvertrag ist ungeklärt." unknownScope,
    exampleCase "GR-liquidation-use-of-thing" "Für den Sachgebrauch wird bei Rücktritt eine unangemessen hohe Vergütung vorbehalten." (liquidation .rescission (.fee .useOfThing) .yes),
    exampleCase "GR-liquidation-use-of-right" "Für die Rechtsnutzung wird bei Kündigung eine unangemessen hohe Vergütung vorbehalten." (liquidation .termination (.fee .useOfRight) .yes),
    exampleCase "GR-liquidation-services" "Für erbrachte Leistungen wird bei Kündigung eine unangemessen hohe Vergütung verlangt." (liquidation .termination (.fee .servicesRendered) .yes),
    exampleCase "GR-liquidation-expenses" "Für den Kündigungsfall wird unangemessen hoher Aufwendungsersatz vorbehalten." (liquidation .termination .reimbursement .yes),
    exampleCase "GR-liquidation-appropriate" "Der für den Kündigungsfall vorbehaltene Aufwendungsersatz ist angemessen." (liquidation .termination .reimbursement .no),
    exampleCase "GR-unavailability-no-information" "Der vorgesehene Nichtverfügbarkeitsvorbehalt hält der Prüfung nach Nr. 3 stand. Eine Pflicht zur unverzüglichen Information fehlt." (unavailability .yes .yes .no .no .yes),
    exampleCase "GR-unavailability-no-refund" "Der geprüfte zulässige Lösungsgrund ist die Nichtverfügbarkeit. Die Klausel verpflichtet nicht zur unverzüglichen Rückerstattung." (unavailability .yes .yes .no .yes .no),
    exampleCase "GR-unavailability-both-duties" "Die Klausel enthält beide Pflichten zu unverzüglicher Information und Erstattung beim zulässigen Nichtverfügbarkeitsvorbehalt." (unavailability .yes .yes .no .yes .yes),
    exampleCase "GR-unavailability-rule-three-fails" "Der Lösungsgrund wird im Vertrag nicht angegeben. Der Vorbehalt ist bereits nach Nr. 3 unwirksam." (unavailability .yes .no .no .yes .no),
    exampleCase "GR-assignment-money" "Die Klausel schließt die Abtretbarkeit einer Geldforderung des Vertragspartners gegen den Verwender aus. Beide gesetzlichen Ausnahmen sind ausgeräumt." (assignmentBan .monetaryClaim .no .no .yes .no),
    exampleCase "GR-assignment-payment-services" "Die Klausel betrifft eine Geldforderung aus einem Zahlungsdiensterahmenvertrag." (assignmentBan .monetaryClaim .yes .no .no .no),
    exampleCase "GR-assignment-no-interest" "Abtretung eines anderen Rechts des Vertragspartners ist ausgeschlossen. Ein schützenswertes Verwenderinteresse fehlt." (assignmentBan .otherRight .yes .no .no .no),
    exampleCase "GR-assignment-overriding-interest" "Beim ausgeschlossenen anderen Recht überwiegen die berechtigten Belange des Vertragspartners an der Abtretbarkeit." (assignmentBan .otherRight .no .no .yes .yes),
    exampleCase "GR-assignment-interest-retained" "Das schützenswerte Verwenderinteresse besteht. Ein Überwiegen der berechtigten Belange des Vertragspartners ist ausgeschlossen." (assignmentBan .otherRight .no .no .yes .no),
    exampleCase "GR-assignment-money-retirement" "Die Geldforderung betrifft Versorgungsleistungen im Sinne des Betriebsrentengesetzes." (assignmentBan .monetaryClaim .no .yes .no .no),
    exampleCase "GR-assignment-other-retirement" "Das andere Recht betrifft Versorgungsleistungen im Sinne des Betriebsrentengesetzes." (assignmentBan .otherRight .no .yes .no .yes),
    exampleCase "GR-assignment-retirement-open" "Die Einordnung als ausgenommene Versorgungsleistung bleibt offen." (assignmentBan .monetaryClaim .no .unknown .no .no) ] }

end GermanLegalLean.BGB.StandardTermsReview
