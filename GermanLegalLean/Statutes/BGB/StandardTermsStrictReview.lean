import GermanLegalLean.Statutes.BGB.StandardTermsReview

namespace GermanLegalLean.BGB.StandardTermsStrictReview

abbrev listSource := "bgb.309.1.strict-prohibitions"
abbrev increaseSource := "bgb.309.1.short-price-increase"
abbrev priceOngoingSource := "bgb.309.1.continuing-contract-exception"
abbrev refusalSource := "bgb.309.2.a.section-320-defence"
abbrev retentionSource := "bgb.309.2.b.same-contract-retention"
abbrev acknowledgmentSource := "bgb.309.2.b.defect-acknowledgment"
abbrev setoffUndisputedSource := "bgb.309.3.undisputed-setoff"
abbrev setoffFinalSource := "bgb.309.3.finally-established-setoff"
abbrev reminderSource := "bgb.309.4.statutory-reminder"
abbrev performancePeriodSource := "bgb.309.4.performance-deadline"
abbrev curePeriodSource := "bgb.309.4.cure-deadline"
abbrev lumpClaimSource := "bgb.309.5.lump-sum-claim"
abbrev lumpExcessSource := "bgb.309.5.a.excessive-lump-sum"
abbrev zeroProofSource := "bgb.309.5.b.no-loss-proof"
abbrev lowerProofSource := "bgb.309.5.b.materially-lower-loss-proof"
abbrev penaltyRefusalSource := "bgb.309.6.nonacceptance-penalty"
abbrev penaltyDelaySource := "bgb.309.6.late-acceptance-penalty"
abbrev penaltyPaymentSource := "bgb.309.6.payment-default-penalty"
abbrev penaltyExitSource := "bgb.309.6.contract-exit-penalty"
abbrev personalOwnSource := "bgb.309.7.a.personal-user-negligence"
abbrev personalAgentSource := "bgb.309.7.a.personal-agent-fault"
abbrev otherOwnSource := "bgb.309.7.b.other-user-gross-negligence"
abbrev otherAgentSource := "bgb.309.7.b.other-agent-gross-fault"
abbrev transitSource := "bgb.309.7.transit-exception"
abbrev lotterySource := "bgb.309.7.lottery-exception"
abbrev exitSource := "bgb.309.8.a.loss-of-exit-right"
abbrev exitTransitSource := "bgb.309.8.a.transit-exception"
abbrev defectsSource := "bgb.309.8.b.new-goods-and-works"
abbrev excludeDefectsSource := "bgb.309.8.b.aa.exclude-defect-claims"
abbrev referThirdSource := "bgb.309.8.b.aa.refer-to-third-party"
abbrev litigateThirdSource := "bgb.309.8.b.aa.require-prior-litigation"
abbrev cureOnlySource := "bgb.309.8.b.bb.cure-only"
abbrev reductionSource := "bgb.309.8.b.bb.reserve-reduction"
abbrev rescissionSource := "bgb.309.8.b.bb.reserve-rescission"
abbrev expensesPurchaseSource := "bgb.309.8.b.cc.purchase-cure-expenses"
abbrev expensesInstallationSource := "bgb.309.8.b.cc.installation-expenses"
abbrev expensesWorkSource := "bgb.309.8.b.cc.work-cure-expenses"
abbrev payAllSource := "bgb.309.8.b.dd.full-prepayment"
abbrev payPartSource := "bgb.309.8.b.dd.disproportionate-prepayment"
abbrev hiddenDefectSource := "bgb.309.8.b.ee.hidden-defect-deadline"
abbrev limitationPurchaseSource := "bgb.309.8.b.ff.building-purchase-limitation"
abbrev limitationWorkSource := "bgb.309.8.b.ff.building-work-limitation"
abbrev limitationYearSource := "bgb.309.8.b.ff.under-one-year"
abbrev periodicSource := "bgb.309.9.recurring-performance"
abbrev initialTermSource := "bgb.309.9.a.initial-term"
abbrev renewalSource := "bgb.309.9.b.binding-renewal"
abbrev indefiniteSource := "bgb.309.9.b.indefinite-renewal"
abbrev postRenewalNoticeSource := "bgb.309.9.b.notice-after-renewal"
abbrev initialNoticeSource := "bgb.309.9.c.initial-notice"
abbrev bundleSource := "bgb.309.9.bundle-exception"
abbrev insuranceSource := "bgb.309.9.insurance-exception"
abbrev substitutionSource := "bgb.309.10.substitution-of-party"
abbrev namedThirdSource := "bgb.309.10.a.third-party-named"
abbrev exitOnSubstitutionSource := "bgb.309.10.b.exit-option"
abbrev agentOwnSource := "bgb.309.11.a.own-liability"
abbrev agentUnauthorizedSource := "bgb.309.11.b.unauthorized-liability"
abbrev burdenSource := "bgb.309.12.disadvantageous-burden"
abbrev usersDomainSource := "bgb.309.12.a.users-domain"
abbrev confirmationsSource := "bgb.309.12.b.confirmation-of-facts"
abbrev separateSignedSource := "bgb.309.12.separate-signature-exception"
abbrev separateQualifiedSource := "bgb.309.12.qualified-signature-exception"
abbrev formalitiesSource := "bgb.309.13.declaration-form-scope"
abbrev stricterWrittenSource := "bgb.309.13.a.stricter-than-written"
abbrev stricterTextSource := "bgb.309.13.b.stricter-than-text"
abbrev specialReceiptSource := "bgb.309.13.c.special-receipt"
abbrev proceedingsSource := "bgb.309.14.prior-dispute-resolution"
abbrev workPaymentSource := "bgb.309.15.work-contract"
abbrev instalment632Source := "bgb.309.15.a.section-632a-instalment"
abbrev instalment650Source := "bgb.309.15.a.section-650m-instalment"
abbrev securityNoneSource := "bgb.309.15.b.no-security"
abbrev securityLowerSource := "bgb.309.15.b.reduced-security"

structure Applicability309 where
  reasons : List StandardTermsReview.ScopeReason := []
  directlyApplicable : Evidence := .unknown
  deriving Repr

def Applicability309.guard (scope : Applicability309) : Guard := .all [
  .fact "§-310-Regime für die unmittelbare Prüfung nach § 309 bezeichnet"
    (if scope.reasons.isEmpty then .unknown else .yes),
  .fact s!"Unmittelbare Prüfung nach § 309 anhand von § 310 festgestellt ({String.intercalate ", " (scope.reasons.map StandardTermsReview.ScopeReason.label)})"
    scope.directlyApplicable]

inductive Comparison where
  | below | equal | above | unknown | disputed
  deriving BEq, Repr

def Comparison.test (value : Comparison) (predicate : Comparison → Bool) : Evidence :=
  match value with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if predicate value then .yes else .no

structure LegalPeriodComparison where
  relation : Comparison := .unknown
  legallyDetermined : Evidence := .unknown
  deriving Repr

def LegalPeriodComparison.guard (comparison : LegalPeriodComparison) (reference question source : String)
    (test : Comparison → Bool) : Guard := .all [
  .fact s!"Rechtlich bestimmter Fristvergleich mit {reference}" comparison.legallyDetermined [source],
  .fact question (comparison.relation.test test) [source]]

structure PriceIncrease where
  permitsIncreaseForGoodsOrServices : Evidence := .unknown
  suppliedWithin : LegalPeriodComparison := {}
  continuingObligations : Evidence := .unknown
  deriving Repr

inductive Restriction where
  | excluded | limited | dependsOnDefectAcknowledgment | none | unknown | disputed
  deriving BEq, Repr

def Restriction.test (value : Restriction) (predicate : Restriction → Bool) : Evidence :=
  match value with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if predicate value then .yes else .no

def Restriction.guard (restriction : Restriction) (label source : String) : Guard :=
  .fact label (restriction.test (· != .none)) [source]

structure PaymentDefence where
  counterpartHasSection320Defence : Evidence := .unknown
  restriction : Restriction := .unknown
  deriving Repr

structure Retention where
  counterpartHasRetentionRight : Evidence := .unknown
  fromSameContract : Evidence := .unknown
  restriction : Restriction := .unknown
  deriving Repr

structure Setoff where
  counterpartBarredFromSetoff : Evidence := .unknown
  claimUndisputed : Evidence := .unknown
  claimFinallyEstablished : Evidence := .unknown
  deriving Repr

inductive PriorConduct where
  | remind | allowPerformance | allowCure
  deriving Repr

def PriorConduct.describes : PriorConduct → String × String × String
  | .remind => ("reminder", "Mahnung des Vertragspartners", reminderSource)
  | .allowPerformance => ("performance-deadline", "Fristsetzung für die Leistung", performancePeriodSource)
  | .allowCure => ("cure-deadline", "Fristsetzung für die Nacherfüllung", curePeriodSource)

structure ReliefFromPrerequisite where
  kind : PriorConduct
  statutorilyRequiredFromUser : Evidence := .unknown
  clauseRelievesUser : Evidence := .unknown
  deriving Repr

inductive LossKind where
  | damage | diminution
  deriving Repr

def LossKind.label : LossKind → String
  | .damage => "Schadensersatz" | .diminution => "Ersatz einer Wertminderung"

structure LumpSum where
  lossKind : LossKind
  usersLumpSumClaim : Evidence := .unknown
  amount : Option Nat := none
  usualLoss : Option Nat := none
  comparisonBasisEstablished : Evidence := .unknown
  expresslyAllowsProofOfZero : Evidence := .unknown
  expresslyAllowsProofOfMateriallyLess : Evidence := .unknown
  deriving Repr

inductive PenaltyTrigger where
  | nonacceptance | lateAcceptance | paymentDefault | exitingContract
  deriving Repr

def PenaltyTrigger.describes : PenaltyTrigger → String × String × String
  | .nonacceptance => ("nonacceptance", "Nichtabnahme der Leistung", penaltyRefusalSource)
  | .lateAcceptance => ("late-acceptance", "verspätete Abnahme der Leistung", penaltyDelaySource)
  | .paymentDefault => ("payment-default", "Zahlungsverzug", penaltyPaymentSource)
  | .exitingContract => ("exit", "Lösung des anderen Vertragsteils vom Vertrag", penaltyExitSource)

structure Penalty where
  trigger : PenaltyTrigger
  penaltyOwedToUser : Evidence := .unknown
  triggerMatchesClause : Evidence := .unknown
  deriving Repr

inductive Fault where
  | negligence | grossNegligence | intent | none | unknown | disputed
  deriving BEq, Repr

def Fault.test (fault : Fault) (predicate : Fault → Bool) : Evidence :=
  match fault with
  | .unknown => .unknown
  | .disputed => .disputed
  | _ => if predicate fault then .yes else .no

inductive ResponsibleActor where
  | termsUser | statutoryRepresentative | performingAgent | other | unknown | disputed
  deriving Repr

def ResponsibleActor.label : ResponsibleActor → String
  | .termsUser => "Verwender"
  | .statutoryRepresentative => "gesetzlicher Vertreter"
  | .performingAgent => "Erfüllungsgehilfe"
  | .other => "Andere Person"
  | .unknown | .disputed => "Urheber der Pflichtverletzung offen"

inductive Harm where
  | life | body | health | other
  deriving Repr

def Harm.label : Harm → String
  | .life => "Verletzung des Lebens" | .body => "Verletzung des Körpers"
  | .health => "Verletzung der Gesundheit" | .other => "sonstiger Schaden"

structure TransitException where
  mode : StandardTerms.TransitMode
  scheduled : Evidence := .unknown
  approvingPBefGTermsOrTariffs : Evidence := .unknown
  protectionFallsWithinException : Evidence := .unknown
  noDisadvantageComparedWithTransportConditions1970 : Evidence := .unknown
  deriving Repr

def TransitException.guard (transit : TransitException) : Guard := .all [
  .fact transit.mode.label transit.mode.qualification [transitSource],
  .fact "Beförderung im Linienverkehr" transit.scheduled [transitSource],
  .fact "Bedingungen oder Tarifvorschriften nach PBefG genehmigt" transit.approvingPBefGTermsOrTariffs
    [transitSource],
  .fact "Klausel fällt in den sachlichen Umfang der Verkehrsausnahme" transit.protectionFallsWithinException
    [transitSource],
  .fact "Keine für den Fahrgast nachteilige Abweichung von der Beförderungsbedingungen-Verordnung vom 27. Februar 1970"
    transit.noDisadvantageComparedWithTransportConditions1970 [transitSource]]

inductive GameKind where
  | lottery | prizeDraw
  deriving Repr

def GameKind.label : GameKind → String
  | .lottery => "Lotterievertrag" | .prizeDraw => "Ausspielvertrag"

structure LotteryException where
  kind : GameKind
  governmentApproved : Evidence := .unknown
  protectionFallsWithinException : Evidence := .unknown
  deriving Repr

def LotteryException.guard (lottery : LotteryException) : Guard := .all [
  .fact s!"Staatlich genehmigter {lottery.kind.label}" lottery.governmentApproved [lotterySource],
  .fact "Klausel fällt in den sachlichen Umfang der Haftungsbeschränkung für diesen Vertrag"
    lottery.protectionFallsWithinException [lotterySource]]

structure LiabilityChange where
  restriction : Restriction := .unknown
  harm : Harm
  actor : ResponsibleActor
  fault : Fault := .unknown
  harmDueToActorsBreach : Evidence := .unknown
  transit : StandardTerms.Record TransitException := {}
  lottery : StandardTerms.Record LotteryException := {}
  deriving Repr

structure ContractExitRestriction where
  restrictsCounterpartExitRight : Restriction := .unknown
  userResponsibleForBreach : Evidence := .unknown
  breachConsistsInDefectOfItemOrWork : Evidence := .unknown
  applicableTransit : StandardTerms.Record TransitException := {}
  deriving Repr

inductive DefectsContract where
  | newlyMadeGoods | works | other | unknown | disputed
  deriving Repr

def DefectsContract.guard : DefectsContract → Guard
  | .newlyMadeGoods => .fact "Vertrag über Lieferung neu hergestellter Sachen" .yes [defectsSource]
  | .works => .fact "Vertrag über Werkleistungen" .yes [defectsSource]
  | .other => .fact "Vertrag über Lieferungen neu hergestellter Sachen oder Werkleistungen" .no [defectsSource]
  | .unknown => .fact "Vertragstyp für den Anwendungsbereich der Mängelklauseln" .unknown [defectsSource]
  | .disputed => .fact "Vertragstyp für den Anwendungsbereich der Mängelklauseln" .disputed [defectsSource]

inductive DefectExtent where
  | entire | parts
  deriving Repr

def DefectExtent.label : DefectExtent → String
  | .entire => "insgesamt" | .parts => "bezüglich einzelner Teile"

inductive DefectReferral where
  | exclude | thirdPartyRight | requirePriorLitigation
  deriving Repr

def DefectReferral.describes : DefectReferral → String × String × String
  | .exclude => ("excluded", "Ausschluss der Mängelansprüche", excludeDefectsSource)
  | .thirdPartyRight => ("redirected", "Beschränkung auf Ansprüche gegen Dritte", referThirdSource)
  | .requirePriorLitigation => ("litigation", "Bindung an vorherige gerichtliche Inanspruchnahme Dritter", litigateThirdSource)

structure DefectClaimChange where
  extent : DefectExtent
  change : DefectReferral
  concernsClaimsAgainstUser : Evidence := .unknown
  clauseHasThisEffect : Evidence := .unknown
  deriving Repr

structure CureOnly where
  extent : DefectExtent
  limitsDefectClaimsToCure : Evidence := .unknown
  explicitlyReservesReductionIfCureFails : Evidence := .unknown
  constructionIsSubjectOfDefectLiability : Evidence := .unknown
  explicitlyReservesChoiceOfWithdrawalIfCureFails : Evidence := .unknown
  deriving Repr

inductive CureExpenseBasis where
  | purchase439Two | purchase439Three | work635Two
  deriving Repr

def CureExpenseBasis.describes : CureExpenseBasis → String × String × String
  | .purchase439Two => ("purchase-expenses", "§ 439 Abs. 2", expensesPurchaseSource)
  | .purchase439Three => ("installation-expenses", "§ 439 Abs. 3", expensesInstallationSource)
  | .work635Two => ("work-expenses", "§ 635 Abs. 2", expensesWorkSource)

structure DefectCureExpense where
  legalBasis : CureExpenseBasis
  statutoryDutyAppliesToUser : Evidence := .unknown
  excludedOrLimited : Restriction := .unknown
  deriving Repr

inductive PaymentBeforeCureKind where
  | full | fraction
  deriving Repr

structure PaymentBeforeCure where
  kind : PaymentBeforeCureKind
  cureConditionalOnPayment : Evidence := .unknown
  portionDisproportionateGivenDefect : Evidence := .unknown
  deriving Repr

inductive LimitationClass where
  | section438Building | section634aBuilding | other | unknown | disputed
  deriving Repr

def LimitationClass.reference : LimitationClass → String
  | .section438Building => "§ 438 Abs. 1 Nr. 2"
  | .section634aBuilding => "§ 634a Abs. 1 Nr. 2"
  | .other => "die Einjahresgrenze ab gesetzlichem Verjährungsbeginn"
  | .unknown | .disputed => "den rechtlich zu bestimmenden Verjährungstatbestand"

def LimitationClass.known : LimitationClass → Evidence
  | .unknown => .unknown | .disputed => .disputed | _ => .yes

structure DefectNotificationDeadline where
  concernsNonObviousDefect : Evidence := .unknown
  clauseSetsForfeitureDeadline : Evidence := .unknown
  reference : LimitationClass
  noticeVsPermittedLimitation : LegalPeriodComparison := {}
  deriving Repr

structure DefectLimitationClause where
  reference : LimitationClass
  concernsClaimsForDefectAgainstUser : Evidence := .unknown
  clauseMakesLimitationEasier : Evidence := .unknown
  resultingPeriodFromStatutoryStart : LegalPeriodComparison := {}
  deriving Repr

inductive DefectsFeature where
  | claims (judgment : DefectClaimChange)
  | cureOnly (judgment : CureOnly)
  | expenses (judgment : DefectCureExpense)
  | payBeforeCure (judgment : PaymentBeforeCure)
  | noticeDeadline (judgment : DefectNotificationDeadline)
  | limitation (judgment : DefectLimitationClause)
  deriving Repr

inductive RecurringService where
  | goods | service | works
  deriving Repr

def RecurringService.label : RecurringService → String
  | .goods => "Lieferung von Waren" | .service => "Dienstleistungen" | .works => "Werkleistungen"

structure RecurringContract where
  performance : RecurringService
  suppliedRegularlyByUser : Evidence := .unknown
  jointlySoldBundle : Evidence := .unknown
  insuranceContract : Evidence := .unknown
  deriving Repr

structure PeriodicTerm where
  bindsCounterpart : Evidence := .unknown
  periodComparedWithTwoYears : LegalPeriodComparison := {}
  deriving Repr

structure PeriodicRenewal where
  tacitRenewalBindsCounterpart : Evidence := .unknown
  onlyIndefinite : Evidence := .unknown
  cancellationAnytime : Evidence := .unknown
  postRenewalNoticeComparedWithOneMonth : LegalPeriodComparison := {}
  deriving Repr

structure InitialCancellationNotice where
  bindsCounterpartBeforeEndOfInitialTerm : Evidence := .unknown
  periodComparedWithOneMonth : LegalPeriodComparison := {}
  deriving Repr

inductive RecurringFeature where
  | initialTerm (judgment : PeriodicTerm)
  | renewal (judgment : PeriodicRenewal)
  | initialNotice (judgment : InitialCancellationNotice)
  deriving Repr

inductive ChangeContractKind where
  | purchase | loan | service | works | other | unknown | disputed
  deriving Repr

def ChangeContractKind.guard : ChangeContractKind → Guard
  | .purchase => .fact "Kaufvertrag" .yes [substitutionSource]
  | .loan => .fact "Darlehensvertrag" .yes [substitutionSource]
  | .service => .fact "Dienstvertrag" .yes [substitutionSource]
  | .works => .fact "Werkvertrag" .yes [substitutionSource]
  | .other => .fact "Kauf-, Darlehens-, Dienst- oder Werkvertrag" .no [substitutionSource]
  | .unknown => .fact "Vertragstyp für den Wechsel des Vertragspartners" .unknown [substitutionSource]
  | .disputed => .fact "Vertragstyp für den Wechsel des Vertragspartners" .disputed [substitutionSource]

structure PartySubstitution where
  contract : ChangeContractKind
  thirdPartyAssumesOrCanAssumeRightsAndDuties : Evidence := .unknown
  thirdPartyNamedInClause : Evidence := .unknown
  counterpartCanExit : Evidence := .unknown
  deriving Repr

structure AgentOwnLiability where
  agentConcludesForCounterpart : Evidence := .unknown
  clauseImposesOwnLiabilityOrStandIn : Evidence := .unknown
  expressAndSeparateDeclaration : Evidence := .unknown
  deriving Repr

structure AgentUnauthorizedLiability where
  agentConcludesForCounterpart : Evidence := .unknown
  unauthorizedRepresentation : Evidence := .unknown
  clauseLiabilityExceedsSection179 : Evidence := .unknown
  deriving Repr

structure AcknowledgmentOfReceipt where
  concernsReceipt : Evidence := .unknown
  signedSeparately : Evidence := .unknown
  separatelyQualifiedElectronicallySigned : Evidence := .unknown
  deriving Repr

inductive ProofBurdenKind where
  | otherChange | usersDomain | confirmationOfFacts (acknowledgment : AcknowledgmentOfReceipt)
  deriving Repr

structure ProofBurden where
  kind : ProofBurdenKind
  clauseChangesBurdenToCounterpartsDetriment : Evidence := .unknown
  concernsCircumstancesInUsersDomain : Evidence := .unknown
  counterpartConfirmsFacts : Evidence := .unknown
  deriving Repr

inductive Addressee where
  | user | thirdParty
  deriving Repr

def Addressee.label : Addressee → String
  | .user => "dem Verwender" | .thirdParty => "einem Dritten"

structure Formalities where
  addressee : Addressee
  concernsDeclarationOrNotice : Evidence := .unknown
  contractRequiresStatutoryNotarization : Evidence := .unknown
  stricterThanWritten : Evidence := .unknown
  stricterThanText : Evidence := .unknown
  requiresSpecialReceipt : Evidence := .unknown
  deriving Repr

structure CourtAccessRestriction where
  appliesToCounterpartsClaimsAgainstUser : Evidence := .unknown
  lawsuitOnlyAfterSettlementAttempt : Evidence := .unknown
  attemptInExtrajudicialDisputeResolution : Evidence := .unknown
  deriving Repr

inductive InstalmentBasis where
  | section632a | section650m
  deriving Repr

def InstalmentBasis.describes : InstalmentBasis → String × String × String
  | .section632a => ("632a", "§ 632a Abs. 1", instalment632Source)
  | .section650m => ("650m", "§ 650m Abs. 1", instalment650Source)

structure InstalmentClause where
  worksContract : Evidence := .unknown
  paymentForPartialPerformance : Evidence := .unknown
  reference : InstalmentBasis
  substantiallyHigherThanApplicableStatute : Evidence := .unknown
  deriving Repr

inductive SecurityReduction where
  | noneRequired | insufficient
  deriving Repr

structure SecurityClause where
  worksContract : Evidence := .unknown
  statutorySecurityRequired : Evidence := .unknown
  kind : SecurityReduction
  clauseHasThisEffect : Evidence := .unknown
  deriving Repr

inductive Feature where
  | price (judgment : PriceIncrease)
  | paymentDefence (judgment : PaymentDefence)
  | retention (judgment : Retention)
  | setoff (judgment : Setoff)
  | prerequisite (judgment : ReliefFromPrerequisite)
  | lumpSum (judgment : LumpSum)
  | penalty (judgment : Penalty)
  | liability (judgment : LiabilityChange)
  | lossOfExit (judgment : ContractExitRestriction)
  | defects (contract : DefectsContract) (judgment : DefectsFeature)
  | duration (contract : RecurringContract) (judgment : RecurringFeature)
  | partySubstitution (judgment : PartySubstitution)
  | agentOwn (judgment : AgentOwnLiability)
  | agentUnauthorized (judgment : AgentUnauthorizedLiability)
  | proofBurden (judgment : ProofBurden)
  | formalities (judgment : Formalities)
  | courtRestriction (judgment : CourtAccessRestriction)
  | instalments (judgment : InstalmentClause)
  | security (judgment : SecurityClause)
  deriving Repr

structure Facts where
  priorReview : StandardTermsReview.Facts
  scope309 : Applicability309 := {}
  features : List Feature := []
  deriving Repr

inductive Effect where
  | invalid (reason : String) | exception (reason : String)
  deriving Repr

def Effect.render : Effect → String
  | .invalid reason => "Unwirksamkeit im geprüften Klauselumfang wegen " ++ reason
  | .exception reason => "Ausnahme von der bezeichneten Unwirksamkeitsregel nach " ++ reason

def Effect.isInvalid : Effect → Bool
  | .invalid _ => true
  | _ => false

def Facts.controlled (facts : Facts) : Guard := .all [
  facts.priorReview.controlledTerm, facts.priorReview.relation.material, facts.scope309.guard]

structure RuleContext where
  facts : Facts
  index : Nat
  qualifiers : Guard := .top

def RuleContext.branch (context : RuleContext) (key : String) (sources : List String)
    (effect : Effect) (conditions : Guard) : Branch Effect :=
  ⟨s!"{key}-{context.index}", listSource :: sources, context.facts.priorReview.terms.term.subject,
    effect, .all [context.facts.controlled, context.qualifiers, conditions], none⟩

def RuleContext.invalid (context : RuleContext) (key : String) (sources : List String)
    (reason : String) (conditions : Guard) : Branch Effect :=
  context.branch key sources (.invalid reason) conditions

def RuleContext.exception (context : RuleContext) (key : String) (sources : List String)
    (reason : String) (conditions : Guard) : Branch Effect :=
  context.branch key sources (.exception reason) conditions

def PriceIncrease.rules (price : PriceIncrease) (context : RuleContext) : List (Branch Effect) :=
  let qualification := Guard.all [
    .fact "Klausel ermöglicht Erhöhung des Entgelts für die Waren oder Leistungen"
      price.permitsIncreaseForGoodsOrServices [increaseSource],
    price.suppliedWithin.guard "vier Kalendermonaten ab Vertragsschluss"
      "Lieferung oder Leistung soll innerhalb von vier Monaten erfolgen" increaseSource (· != .above)]
  let ongoing := Guard.fact "Waren oder Leistungen im Rahmen eines Dauerschuldverhältnisses"
    price.continuingObligations [priceOngoingSource]
  [context.invalid "309-1-short-increase" [increaseSource, priceOngoingSource]
    "kurzfristiger Preiserhöhung (§ 309 Nr. 1)" (.all [qualification, .deny ongoing]),
   context.exception "309-1-continuing-relationship" [priceOngoingSource]
    "§ 309 Nr. 1 bei Waren oder Leistungen im Dauerschuldverhältnis" (.all [qualification, ongoing])]

def PaymentDefence.rules (defence : PaymentDefence) (context : RuleContext) : List (Branch Effect) :=
  [context.invalid "309-2-section320" [refusalSource]
    "Ausschlusses oder Einschränkung des Leistungsverweigerungsrechts (§ 309 Nr. 2 Buchst. a)"
    (.all [.fact "Leistungsverweigerungsrecht des Vertragspartners aus § 320"
        defence.counterpartHasSection320Defence [refusalSource],
      defence.restriction.guard "Leistungsverweigerungsrecht ausgeschlossen oder eingeschränkt" refusalSource])]

def Retention.rules (retention : Retention) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.all [
    .fact "Vertragspartner hat ein Zurückbehaltungsrecht" retention.counterpartHasRetentionRight [retentionSource],
    .fact "Zurückbehaltungsrecht beruht auf demselben Vertragsverhältnis" retention.fromSameContract [retentionSource]]
  [context.invalid "309-2-retention" [retentionSource]
    "Ausschlusses oder Einschränkung eines Zurückbehaltungsrechts (§ 309 Nr. 2 Buchst. b)"
    (.all [base, .fact "Zurückbehaltungsrecht durch allgemeinen Ausschluss oder Einschränkung beschnitten"
      (retention.restriction.test fun kind => kind == .excluded || kind == .limited) [retentionSource]]),
   context.invalid "309-2-defect-recognition" [retentionSource, acknowledgmentSource]
    "Bindung des Zurückbehaltungsrechts an Mängelanerkennung (§ 309 Nr. 2 Buchst. b)"
    (.all [base, .fact "Zurückbehaltungsrecht hängt von Mängelanerkennung des Verwenders ab"
      (retention.restriction.test (· == .dependsOnDefectAcknowledgment)) [acknowledgmentSource]])]

def Setoff.rules (setoff : Setoff) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.fact "Klausel nimmt dem Vertragspartner die Aufrechnungsbefugnis"
    setoff.counterpartBarredFromSetoff [setoffUndisputedSource, setoffFinalSource]
  [context.invalid "309-3-undisputed" [setoffUndisputedSource]
    "Aufrechnungsverbots für unbestrittene Forderung (§ 309 Nr. 3)"
    (.all [base, .fact "Aufrechnungsforderung ist unbestritten" setoff.claimUndisputed [setoffUndisputedSource]]),
   context.invalid "309-3-final" [setoffFinalSource]
    "Aufrechnungsverbots für rechtskräftig festgestellte Forderung (§ 309 Nr. 3)"
    (.all [base, .fact "Aufrechnungsforderung ist rechtskräftig festgestellt" setoff.claimFinallyEstablished [setoffFinalSource]])]

def ReliefFromPrerequisite.rules (relief : ReliefFromPrerequisite) (context : RuleContext) : List (Branch Effect) :=
  let (key, name, source) := relief.kind.describes
  [context.invalid ("309-4-" ++ key) [source]
    ("Freistellung von der gesetzlichen Obliegenheit zur " ++ name ++ " (§ 309 Nr. 4)")
    (.all [.fact ("Gesetzliche Obliegenheit für den Verwender zur " ++ name)
        relief.statutorilyRequiredFromUser [source],
      .fact "Klausel stellt den Verwender von der bezeichneten Obliegenheit frei"
        relief.clauseRelievesUser [source]])]

def LumpSum.rules (claim : LumpSum) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.fact s!"Pauschalierter Anspruch des Verwenders auf {claim.lossKind.label}"
    claim.usersLumpSumClaim [lumpClaimSource]
  let excessive := Guard.all [
    .fact "Pauschale und nach gewöhnlichem Lauf zu erwartender Vergleichswert rechtlich bestimmt"
      claim.comparisonBasisEstablished [lumpExcessSource],
    match claim.amount, claim.usualLoss with
    | some amount, some expected => .check s!"Pauschale {amount} übersteigt gewöhnlichen Vergleichswert {expected} in derselben Recheneinheit"
        (expected < amount)
    | _, _ => .fact "Vergleichbare Beträge der Pauschale und des gewöhnlichen Vergleichswerts" .unknown [lumpExcessSource]]
  [context.invalid "309-5-excessive" [lumpClaimSource, lumpExcessSource]
    "Pauschale über dem gewöhnlichen Vergleichswert (§ 309 Nr. 5 Buchst. a)" (.all [base, excessive]),
   context.invalid "309-5-no-zero-proof" [lumpClaimSource, zeroProofSource]
    "Pauschale ohne ausdrückliche Gestattung des Nachweises, dass kein Schaden oder keine Wertminderung eingetreten ist (§ 309 Nr. 5 Buchst. b)"
    (.all [base, .deny (.fact "Nachweis von fehlendem Schaden oder fehlender Wertminderung ausdrücklich gestattet"
      claim.expresslyAllowsProofOfZero [zeroProofSource])]),
   context.invalid "309-5-no-lower-proof" [lumpClaimSource, lowerProofSource]
    "Pauschale ohne ausdrückliche Gestattung des Nachweises wesentlich geringeren Schadens oder Wertverlusts (§ 309 Nr. 5 Buchst. b)"
    (.all [base, .deny (.fact "Nachweis eines wesentlich geringeren Schadens oder Wertverlusts ausdrücklich gestattet"
      claim.expresslyAllowsProofOfMateriallyLess [lowerProofSource])])]

def Penalty.rules (penalty : Penalty) (context : RuleContext) : List (Branch Effect) :=
  let (key, name, source) := penalty.trigger.describes
  [context.invalid ("309-6-" ++ key) [source] ("Vertragsstrafe für " ++ name ++ " (§ 309 Nr. 6)")
    (.all [.fact "Klausel verspricht dem Verwender Zahlung einer Vertragsstrafe" penalty.penaltyOwedToUser [source],
      .fact ("Bestimmter Auslöser der Klausel ist " ++ name) penalty.triggerMatchesClause [source]])]

def ResponsibleActor.forUser : ResponsibleActor → Evidence
  | .termsUser => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no

def ResponsibleActor.forRepresentativeOrAgent : ResponsibleActor → Evidence
  | .statutoryRepresentative | .performingAgent => .yes
  | .unknown => .unknown | .disputed => .disputed | _ => .no

def LiabilityChange.rules (liability : LiabilityChange) (context : RuleContext) : List (Branch Effect) :=
  let transit := liability.transit.guard "Verkehrsausnahme für die Haftungsklausel" [transitSource]
    TransitException.guard
  let (own, agent, ownPath, agentPath, additional, division) := match liability.harm with
    | .other => (otherOwnSource, otherAgentSource,
        (fun (fault : Fault) => fault == Fault.grossNegligence),
        (fun (fault : Fault) => fault == Fault.grossNegligence || fault == Fault.intent),
        liability.lottery.guard "Lotterie- oder Ausspielausnahme" [lotterySource] LotteryException.guard,
        "Buchst. b")
    | .life | .body | .health => (personalOwnSource, personalAgentSource,
        (fun (fault : Fault) => fault == Fault.negligence || fault == Fault.grossNegligence),
        (fun (fault : Fault) => fault == Fault.negligence || fault == Fault.grossNegligence || fault == Fault.intent),
        Guard.bottom, "Buchst. a")
  let general := Guard.all [
    .fact "Klausel schließt Haftung aus oder begrenzt sie" (liability.restriction.test (· != .none)) [own, agent],
    .fact s!"Schaden ({liability.harm.label}) beruht auf einer Pflichtverletzung ({liability.actor.label})"
      liability.harmDueToActorsBreach [own, agent]]
  let regulated := Guard.all [general, .deny transit, .deny additional]
  let acting := fun name actor => Guard.fact (s!"{liability.actor.label} gehört zur erfassten Gruppe " ++ name) actor
  let affectedOwn := Guard.all [acting "Verwender selbst" liability.actor.forUser,
    .fact "Der Verschuldensgrad des Verwenders fällt unter den bezeichneten Haftungstatbestand"
      (liability.fault.test ownPath) [own]]
  let affectedAgent := Guard.all [acting "gesetzliche Vertreter oder Erfüllungsgehilfen" liability.actor.forRepresentativeOrAgent,
    .fact "Der Verschuldensgrad des Vertreters oder Gehilfen fällt unter den bezeichneten Haftungstatbestand"
      (liability.fault.test agentPath) [agent]]
  [context.invalid "309-7-user" [own, transitSource] s!"Haftungsbeschränkung für eigenes Verschulden (§ 309 Nr. 7 {division})"
     (.all [regulated, affectedOwn]),
   context.invalid "309-7-agent" [agent, transitSource] s!"Haftungsbeschränkung für Vertreter oder Erfüllungsgehilfen (§ 309 Nr. 7 {division})"
     (.all [regulated, affectedAgent]),
   context.exception "309-7-transport" [transitSource] "§ 309 Nr. 7 bei privilegierten Verkehrsbedingungen"
     (.all [general, .any [affectedOwn, affectedAgent], transit]),
   context.exception "309-7-lottery" [lotterySource] "§ 309 Nr. 7 Buchst. b bei staatlich genehmigten Lotterie- oder Ausspielverträgen"
     (.all [general, .any [affectedOwn, affectedAgent], additional])]

def ContractExitRestriction.rules (restriction : ContractExitRestriction) (context : RuleContext) : List (Branch Effect) :=
  let transit := restriction.applicableTransit.guard "Verwiesene Verkehrsausnahme nach Nr. 7"
    [exitTransitSource] TransitException.guard
  let base := Guard.all [
    restriction.restrictsCounterpartExitRight.guard "Recht des anderen Teils zur Lösung vom Vertrag ausgeschlossen oder beschränkt" exitSource,
    .fact "Die Pflichtverletzung ist vom Verwender zu vertreten" restriction.userResponsibleForBreach [exitSource],
    .deny (.fact "Pflichtverletzung besteht in einem Mangel der Kaufsache oder des Werks"
      restriction.breachConsistsInDefectOfItemOrWork [exitSource])]
  [context.invalid "309-8a-exit" [exitSource, exitTransitSource]
    "Beschränkung des Lösungsrechts bei zu vertretender anderer Pflichtverletzung (§ 309 Nr. 8 Buchst. a)"
    (.all [base, .deny transit]),
   context.exception "309-8a-transport" [exitTransitSource, transitSource]
    "§ 309 Nr. 8 Buchst. a bei privilegierten Verkehrsbedingungen" (.all [base, transit])]

def DefectClaimChange.rules (change : DefectClaimChange) (context : RuleContext) : List (Branch Effect) :=
  let (key, name, source) := change.change.describes
  [context.invalid ("309-8b-aa-" ++ key) [defectsSource, source]
    (name ++ " gegen den Verwender " ++ change.extent.label ++ " (§ 309 Nr. 8 Buchst. b Doppelbuchst. aa)")
    (.all [.fact "Betroffen sind Mängelansprüche gerade gegen den Verwender" change.concernsClaimsAgainstUser [source],
      .fact name change.clauseHasThisEffect [source]])]

def CureOnly.rules (clause : CureOnly) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.fact s!"Mängelansprüche {clause.extent.label} auf Nacherfüllung beschränkt"
    clause.limitsDefectClaimsToCure [cureOnlySource]
  let reduction := Guard.fact "Bei Fehlschlagen ist Minderung ausdrücklich vorbehalten"
    clause.explicitlyReservesReductionIfCureFails [reductionSource]
  let construction := Guard.fact "Bauleistung ist Gegenstand der Mängelhaftung"
    clause.constructionIsSubjectOfDefectLiability [rescissionSource]
  let withdrawal := Guard.fact "Bei Fehlschlagen ist ausdrücklich Rücktritt als Wahlrecht vorbehalten"
    clause.explicitlyReservesChoiceOfWithdrawalIfCureFails [rescissionSource]
  [context.invalid "309-8b-bb-no-reduction" [defectsSource, cureOnlySource, reductionSource]
    "Beschränkung auf Nacherfüllung ohne vorbehaltene Minderung (§ 309 Nr. 8 Buchst. b Doppelbuchst. bb)"
    (.all [base, .deny reduction]),
   context.invalid "309-8b-bb-no-withdrawal" [defectsSource, cureOnlySource, rescissionSource]
    "Beschränkung auf Nacherfüllung ohne vorbehaltenen Rücktritt bei anderer Mängelhaftung als für Bauleistungen (§ 309 Nr. 8 Buchst. b Doppelbuchst. bb)"
    (.all [base, .deny construction, .deny withdrawal]),
   context.exception "309-8b-bb-retained-remedies" [defectsSource, cureOnlySource, reductionSource, rescissionSource]
    "§ 309 Nr. 8 Buchst. b Doppelbuchst. bb bei vorbehaltener Minderung und gegebenenfalls vorbehaltenem Rücktritt"
    (.all [base, reduction, .any [construction, withdrawal]])]

def DefectCureExpense.rules (expense : DefectCureExpense) (context : RuleContext) : List (Branch Effect) :=
  let (key, basis, source) := expense.legalBasis.describes
  [context.invalid ("309-8b-cc-" ++ key) [defectsSource, source]
    ("Ausschlusses oder Beschränkung erforderlicher Nacherfüllungsaufwendungen nach " ++ basis ++
      " (§ 309 Nr. 8 Buchst. b Doppelbuchst. cc)")
    (.all [.fact s!"Gesetzliche Trage- oder Ersatzpflicht des Verwenders für erforderliche Aufwendungen aus {basis}"
        expense.statutoryDutyAppliesToUser [source],
      expense.excludedOrLimited.guard "Pflicht zum Tragen oder Ersetzen eingeschränkt oder ausgeschlossen" source])]

def PaymentBeforeCure.rules (prepayment : PaymentBeforeCure) (context : RuleContext) : List (Branch Effect) :=
  match prepayment.kind with
  | .full => [context.invalid "309-8b-dd-full" [defectsSource, payAllSource]
      "Vorbehalts vollständiger Entgeltzahlung vor Nacherfüllung (§ 309 Nr. 8 Buchst. b Doppelbuchst. dd)"
      (.fact "Nacherfüllung hängt von vorheriger Zahlung des vollständigen Entgelts ab"
        prepayment.cureConditionalOnPayment [payAllSource])]
  | .fraction => [context.invalid "309-8b-dd-disproportionate" [defectsSource, payPartSource]
      "Vorbehalts unverhältnismäßig hoher Teilzahlung vor Nacherfüllung (§ 309 Nr. 8 Buchst. b Doppelbuchst. dd)"
      (.all [.fact "Nacherfüllung hängt von vorheriger Zahlung eines Teils des Entgelts ab"
          prepayment.cureConditionalOnPayment [payPartSource],
        .fact "Geforderter Anteil ist unter Berücksichtigung des Mangels unverhältnismäßig hoch"
          prepayment.portionDisproportionateGivenDefect [payPartSource]])]

def DefectNotificationDeadline.rules (deadline : DefectNotificationDeadline) (context : RuleContext) : List (Branch Effect) :=
  [context.invalid "309-8b-ee-hidden-defect" [defectsSource, hiddenDefectSource]
    "zu kurzer Ausschlussfrist für die Anzeige nicht offensichtlicher Mängel (§ 309 Nr. 8 Buchst. b Doppelbuchst. ee)"
    (.all [.fact "Klausel setzt eine Ausschlussfrist für die Mängelanzeige"
        deadline.clauseSetsForfeitureDeadline [hiddenDefectSource],
      .fact "Die Ausschlussfrist betrifft nicht offensichtliche Mängel"
        deadline.concernsNonObviousDefect [hiddenDefectSource],
      .fact s!"Maßgeblicher zulässiger Verjährungsmaßstab des Doppelbuchst. ff: {deadline.reference.reference}"
        deadline.reference.known [hiddenDefectSource],
      deadline.noticeVsPermittedLimitation.guard deadline.reference.reference
        "Anzeigefrist kürzer als die nach Doppelbuchst. ff zulässige Frist" hiddenDefectSource (· == .below)])]

def DefectLimitationClause.rules (limitation : DefectLimitationClause) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.fact "Die Verjährungsregel betrifft Ansprüche gegen den Verwender wegen eines Mangels"
    limitation.concernsClaimsForDefectAgainstUser [limitationPurchaseSource, limitationWorkSource, limitationYearSource]
  let specific := fun key source =>
    context.invalid key [defectsSource, source]
      ("Erleichterung der Verjährung bei " ++ limitation.reference.reference ++ " (§ 309 Nr. 8 Buchst. b Doppelbuchst. ff)")
      (.all [base, .fact "Die Klausel erleichtert die Verjährung in diesem gesetzlichen Fall"
        limitation.clauseMakesLimitationEasier [source]])
  match limitation.reference with
  | .section438Building => [specific "309-8b-ff-purchase" limitationPurchaseSource]
  | .section634aBuilding => [specific "309-8b-ff-work" limitationWorkSource]
  | .other => [context.invalid "309-8b-ff-year" [defectsSource, limitationYearSource]
      "Verjährungsfrist von weniger als einem Jahr ab gesetzlichem Verjährungsbeginn (§ 309 Nr. 8 Buchst. b Doppelbuchst. ff)"
      (.all [base, limitation.resultingPeriodFromStatutoryStart.guard limitation.reference.reference
        "Bewirkte Frist liegt unter einem Jahr ab dem gesetzlichen Beginn" limitationYearSource (· == .below)])]
  | .unknown | .disputed => [context.invalid "309-8b-ff-open-reference"
      [defectsSource, limitationPurchaseSource, limitationWorkSource, limitationYearSource]
      "einer näher zu bestimmenden Erleichterung der Verjährung (§ 309 Nr. 8 Buchst. b Doppelbuchst. ff)"
      (.all [base, .fact "Maßgeblicher Verjährungstatbestand" limitation.reference.known])]

def DefectsFeature.rules (feature : DefectsFeature) (context : RuleContext) : List (Branch Effect) :=
  match feature with
  | .claims judgment => judgment.rules context
  | .cureOnly clause => clause.rules context
  | .expenses expense => expense.rules context
  | .payBeforeCure payment => payment.rules context
  | .noticeDeadline deadline => deadline.rules context
  | .limitation judgment => judgment.rules context

def RecurringContract.basic (contract : RecurringContract) : Guard :=
  .fact s!"Vertrag über regelmäßige {contract.performance.label} durch den Verwender"
    contract.suppliedRegularlyByUser [periodicSource]

def RecurringFeature.rules (feature : RecurringFeature) (context : RuleContext) : List (Branch Effect) :=
  match feature with
  | .initialTerm term =>
    [context.invalid "309-9-initial-term" [periodicSource, initialTermSource]
      "Bindung durch anfängliche Laufzeit von mehr als zwei Jahren (§ 309 Nr. 9 Buchst. a)"
      (.all [.fact "Anfängliche Laufzeit bindet den anderen Teil" term.bindsCounterpart [initialTermSource],
        term.periodComparedWithTwoYears.guard "zwei Jahren"
          "Anfängliche Bindungsdauer länger als zwei Jahre" initialTermSource (· == .above)])]
  | .renewal judgment =>
    let bound := Guard.fact "Stillschweigende Verlängerung bindet den anderen Teil"
      judgment.tacitRenewalBindsCounterpart [renewalSource]
    let indefinite := Guard.fact "Stillschweigende Verlängerung nur auf unbestimmte Zeit"
      judgment.onlyIndefinite [indefiniteSource]
    let anytime := Guard.fact "Kündigungsrecht jederzeit nach Verlängerung" judgment.cancellationAnytime
      [postRenewalNoticeSource]
    let short := judgment.postRenewalNoticeComparedWithOneMonth.guard "einem Monat"
      "Kündigungsfrist nach Verlängerung höchstens ein Monat" postRenewalNoticeSource (· != .above)
    let long := judgment.postRenewalNoticeComparedWithOneMonth.guard "einem Monat"
      "Kündigungsfrist nach Verlängerung länger als ein Monat" postRenewalNoticeSource (· == .above)
    [context.invalid "309-9-renewal-fixed" [periodicSource, renewalSource, indefiniteSource]
      "bindender stillschweigender Verlängerung auf bestimmte Zeit (§ 309 Nr. 9 Buchst. b)"
      (.all [bound, .deny indefinite]),
     context.invalid "309-9-renewal-no-anytime" [periodicSource, renewalSource, postRenewalNoticeSource]
      "bindender stillschweigender Verlängerung ohne jederzeitiges Kündigungsrecht (§ 309 Nr. 9 Buchst. b)"
      (.all [bound, .deny anytime]),
     context.invalid "309-9-renewal-notice" [periodicSource, renewalSource, postRenewalNoticeSource]
      "bindender stillschweigender Verlängerung mit Kündigungsfrist von mehr als einem Monat (§ 309 Nr. 9 Buchst. b)"
      (.all [bound, long]),
     context.exception "309-9-renewal-exception" [periodicSource, renewalSource, indefiniteSource, postRenewalNoticeSource]
      "§ 309 Nr. 9 Buchst. b bei unbefristeter Verlängerung mit jederzeitiger Kündigung binnen höchstens eines Monats"
      (.all [bound, indefinite, anytime, short])]
  | .initialNotice notice =>
    [context.invalid "309-9-initial-notice" [periodicSource, initialNoticeSource]
      "Kündigungsfrist vor Ende der anfänglichen Laufzeit von mehr als einem Monat (§ 309 Nr. 9 Buchst. c)"
      (.all [.fact "Kündigungsfrist vor Ablauf der zunächst vorgesehenen Vertragsdauer belastet den anderen Teil"
          notice.bindsCounterpartBeforeEndOfInitialTerm [initialNoticeSource],
        notice.periodComparedWithOneMonth.guard "einem Monat"
          "Kündigungsfrist vor dem anfänglichen Vertragsende länger als ein Monat" initialNoticeSource (· == .above)])]

def RecurringContract.rules (contract : RecurringContract) (feature : RecurringFeature) (context : RuleContext) : List (Branch Effect) :=
  let base := contract.basic
  let bundle := Guard.fact "Vertrag über Lieferung zusammengehörig verkaufter Sachen" contract.jointlySoldBundle [bundleSource]
  let insured := Guard.fact "Versicherungsvertrag" contract.insuranceContract [insuranceSource]
  let regulated := { context with qualifiers := .all [base, .deny bundle, .deny insured] }
  feature.rules regulated ++
    [context.exception "309-9-bundle" [periodicSource, bundleSource] "§ 309 Nr. 9 für zusammengehörig verkaufte Sachen"
      (.all [base, bundle]),
     context.exception "309-9-insurance" [periodicSource, insuranceSource] "§ 309 Nr. 9 für Versicherungsverträge"
      (.all [base, insured])]

def PartySubstitution.rules (substitution : PartySubstitution) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.all [substitution.contract.guard,
    .fact "Ein Dritter tritt oder kann anstelle des Verwenders in Vertragsrechte und Vertragspflichten eintreten"
      substitution.thirdPartyAssumesOrCanAssumeRightsAndDuties [substitutionSource]]
  let named := Guard.fact "Klausel bezeichnet den Dritten namentlich" substitution.thirdPartyNamedInClause [namedThirdSource]
  let release := Guard.fact "Klausel räumt dem anderen Teil ein Lösungsrecht ein" substitution.counterpartCanExit [exitOnSubstitutionSource]
  [context.invalid "309-10-substitution" [substitutionSource, namedThirdSource, exitOnSubstitutionSource]
    "Vertragspartnerwechsels ohne Benennung oder Lösungsrecht (§ 309 Nr. 10)"
    (.all [base, .deny named, .deny release]),
   context.exception "309-10-named" [substitutionSource, namedThirdSource]
    "§ 309 Nr. 10 bei namentlich bezeichnetem Dritten" (.all [base, named]),
   context.exception "309-10-exit" [substitutionSource, exitOnSubstitutionSource]
    "§ 309 Nr. 10 bei eingeräumtem Lösungsrecht" (.all [base, release])]

def AgentOwnLiability.rules (liability : AgentOwnLiability) (context : RuleContext) : List (Branch Effect) :=
  [context.invalid "309-11-own" [agentOwnSource] "auferlegter eigener Haftung des Abschlussvertreters (§ 309 Nr. 11 Buchst. a)"
    (.all [.fact "Der Vertreter schließt den Vertrag für den anderen Vertragsteil" liability.agentConcludesForCounterpart [agentOwnSource],
      .fact "Klausel legt dem Vertreter eigene Haftung oder Einstandspflicht auf" liability.clauseImposesOwnLiabilityOrStandIn [agentOwnSource],
      .deny (.fact "Darauf gerichtete ausdrückliche und gesonderte Erklärung des Vertreters ist abgegeben"
        liability.expressAndSeparateDeclaration [agentOwnSource])])]

def AgentUnauthorizedLiability.rules (liability : AgentUnauthorizedLiability) (context : RuleContext) : List (Branch Effect) :=
  [context.invalid "309-11-unauthorized" [agentUnauthorizedSource]
    "Haftung des vollmachtlosen Abschlussvertreters über § 179 hinaus (§ 309 Nr. 11 Buchst. b)"
    (.all [.fact "Der Vertreter schließt den Vertrag für den anderen Vertragsteil" liability.agentConcludesForCounterpart [agentUnauthorizedSource],
      .fact "Der Vertreter handelt ohne Vertretungsmacht" liability.unauthorizedRepresentation [agentUnauthorizedSource],
      .fact "Klausel erlegt dem Vertreter gegenüber § 179 weitergehende Haftung auf"
        liability.clauseLiabilityExceedsSection179 [agentUnauthorizedSource]])]

def ProofBurden.rules (burden : ProofBurden) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.fact "Klausel ändert die Beweislast zum Nachteil des anderen Vertragsteils"
    burden.clauseChangesBurdenToCounterpartsDetriment [burdenSource]
  match burden.kind with
  | .otherChange => [context.invalid "309-12-general" [burdenSource]
      "benachteiligender Beweislaständerung (§ 309 Nr. 12)" base]
  | .usersDomain => [context.invalid "309-12-users-domain" [burdenSource, usersDomainSource]
      "Übertragung der Beweislast für Umstände aus der Sphäre des Verwenders (§ 309 Nr. 12 Buchst. a)"
      (.all [base, .fact "Betroffene Beweisumstände liegen im Verantwortungsbereich des Verwenders"
        burden.concernsCircumstancesInUsersDomain [usersDomainSource]])]
  | .confirmationOfFacts acknowledgment =>
    let qualified := Guard.all [base, .fact "Vertragspartner muss bestimmte Tatsachen bestätigen"
      burden.counterpartConfirmsFacts [confirmationsSource]]
    let receipt := Guard.fact "Tatsachenbestätigung ist ein Empfangsbekenntnis" acknowledgment.concernsReceipt
      [confirmationsSource]
    let signed := Guard.fact "Empfangsbekenntnis gesondert unterschrieben" acknowledgment.signedSeparately
      [separateSignedSource]
    let qualifiedSigned := Guard.fact "Empfangsbekenntnis mit gesonderter qualifizierter elektronischer Signatur versehen"
      acknowledgment.separatelyQualifiedElectronicallySigned [separateQualifiedSource]
    [context.invalid "309-12-confirmation" [burdenSource, confirmationsSource]
      "benachteiligender Tatsachenbestätigung (§ 309 Nr. 12 Buchst. b)"
      (.all [qualified, .deny (.all [receipt, .any [signed, qualifiedSigned]])]),
     context.exception "309-12-signed-receipt" [confirmationsSource, separateSignedSource]
      "§ 309 Nr. 12 Buchst. b für gesondert unterschriebenes Empfangsbekenntnis"
      (.all [qualified, receipt, signed]),
     context.exception "309-12-qualified-receipt" [confirmationsSource, separateQualifiedSource]
      "§ 309 Nr. 12 Buchst. b für Empfangsbekenntnis mit gesonderter qualifizierter elektronischer Signatur"
      (.all [qualified, receipt, qualifiedSigned])]

def Formalities.rules (form : Formalities) (context : RuleContext) : List (Branch Effect) :=
  let base := Guard.fact s!"Anzeige oder Erklärung gegenüber {form.addressee.label}"
    form.concernsDeclarationOrNotice [formalitiesSource]
  let notary := Guard.fact "Für den Vertrag ist durch Gesetz notarielle Beurkundung vorgeschrieben"
    form.contractRequiresStatutoryNotarization [stricterWrittenSource, stricterTextSource]
  [context.invalid "309-13-written" [formalitiesSource, stricterWrittenSource]
    "strengerer Anforderungen als Schriftform bei gesetzlich beurkundungsbedürftigem Vertrag (§ 309 Nr. 13 Buchst. a)"
    (.all [base, notary, .fact "Klauselform strenger als schriftliche Form" form.stricterThanWritten [stricterWrittenSource]]),
   context.invalid "309-13-text" [formalitiesSource, stricterTextSource]
    "strengerer Anforderungen als Textform bei sonstigem Vertrag (§ 309 Nr. 13 Buchst. b)"
    (.all [base, .deny notary, .fact "Klauselform strenger als Textform" form.stricterThanText [stricterTextSource]]),
   context.invalid "309-13-receipt" [formalitiesSource, specialReceiptSource]
    "besonderer Zugangserfordernisse (§ 309 Nr. 13 Buchst. c)"
    (.all [base, .fact "Klausel bindet die Anzeige oder Erklärung an besondere Zugangserfordernisse"
      form.requiresSpecialReceipt [specialReceiptSource]])]

def CourtAccessRestriction.rules (restriction : CourtAccessRestriction) (context : RuleContext) : List (Branch Effect) :=
  [context.invalid "309-14-prior-dispute-resolution" [proceedingsSource]
    "Klagebeschränkung bis zum Versuch außergerichtlicher Streitbeilegung (§ 309 Nr. 14)"
    (.all [.fact "Betroffen sind Ansprüche des anderen Vertragsteils gegen den Verwender"
        restriction.appliesToCounterpartsClaimsAgainstUser [proceedingsSource],
      .fact "Klausel gestattet gerichtliche Geltendmachung erst nach gütlichem Einigungsversuch"
        restriction.lawsuitOnlyAfterSettlementAttempt [proceedingsSource],
      .fact "Versuch muss in einem Verfahren zur außergerichtlichen Streitbeilegung stattfinden"
        restriction.attemptInExtrajudicialDisputeResolution [proceedingsSource]])]

def InstalmentClause.rules (instalment : InstalmentClause) (context : RuleContext) : List (Branch Effect) :=
  let (key, basis, source) := instalment.reference.describes
  [context.invalid ("309-15a-" ++ key) [workPaymentSource, source]
    ("wesentlich überhöhten Abschlags für Teilleistungen gegenüber " ++ basis ++ " (§ 309 Nr. 15 Buchst. a)")
    (.all [.fact "Werkvertrag" instalment.worksContract [workPaymentSource],
      .fact "Klausel berechtigt Verwender zu Abschlagszahlungen für Teilleistungen"
        instalment.paymentForPartialPerformance [source],
      .fact s!"Abschlag ist wesentlich höher als der nach {basis} im Fall zu leistende Betrag"
        instalment.substantiallyHigherThanApplicableStatute [source]])]

def SecurityClause.rules (security : SecurityClause) (context : RuleContext) : List (Branch Effect) :=
  let (key, source, effect) := match security.kind with
    | .noneRequired => ("omitted", securityNoneSource, "Ausschlusses der Sicherheitsleistung")
    | .insufficient => ("reduced", securityLowerSource, "Herabsetzung der Sicherheitsleistung")
  [context.invalid ("309-15b-" ++ key) [workPaymentSource, source] (effect ++ " nach § 650m Abs. 2 (§ 309 Nr. 15 Buchst. b)")
    (.all [.fact "Werkvertrag" security.worksContract [workPaymentSource],
      .fact "Pflicht des Verwenders zur Sicherheitsleistung nach § 650m Abs. 2 rechtlich festgestellt"
        security.statutorySecurityRequired [source],
      .fact effect security.clauseHasThisEffect [source]])]

def Feature.rules (feature : Feature) (context : RuleContext) : List (Branch Effect) :=
  match feature with
  | .price judgment => judgment.rules context
  | .paymentDefence judgment => judgment.rules context
  | .retention judgment => judgment.rules context
  | .setoff judgment => judgment.rules context
  | .prerequisite judgment => judgment.rules context
  | .lumpSum judgment => judgment.rules context
  | .penalty judgment => judgment.rules context
  | .liability judgment => judgment.rules context
  | .lossOfExit judgment => judgment.rules context
  | .defects contract judgment => judgment.rules { context with qualifiers := contract.guard }
  | .duration contract judgment => contract.rules judgment context
  | .partySubstitution judgment => judgment.rules context
  | .agentOwn judgment => judgment.rules context
  | .agentUnauthorized judgment => judgment.rules context
  | .proofBurden judgment => judgment.rules context
  | .formalities judgment => judgment.rules context
  | .courtRestriction judgment => judgment.rules context
  | .instalments judgment => judgment.rules context
  | .security judgment => judgment.rules context

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.features.zipIdx.flatMap fun (feature, index) => feature.rules ⟨facts, index, .top⟩

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

def Facts.anyInvalidity (facts : Facts) : Bool :=
  facts.rules.any fun rule => rule.outcome.isInvalid && rule.supported

/-- Nur der gestützte eigene Unwirksamkeitsbefund wird für dieselbe Klausel
    und Lesart übergeben. Widersprechende Feststellungen bleiben sichtbar. -/
def Facts.assessedInvalidity (facts : Facts) : Option StandardTerms.ContentReview :=
  match facts.priorReview.terms.content.invalidUnderApplicableRule with
  | .no | .disputed => none
  | .unknown | .yes => if facts.anyInvalidity then some ⟨.yes, .yes⟩ else none

def Facts.linkedTerms (facts : Facts) : Option StandardTerms.Facts :=
  facts.assessedInvalidity.map (fun content => { facts.priorReview.terms with content })

theorem no_direct_prohibition_outside_scope (facts : Facts)
    (outside : facts.scope309.directlyApplicable = .no) : facts.controlled.established = false := by
  simp [Facts.controlled, Applicability309.guard, Guard.all, Guard.fact, Guard.established, outside]

theorem no_unfounded_transfer (facts : Facts) (unfounded : facts.anyInvalidity = false) :
    facts.assessedInvalidity = none := by
  unfold Facts.assessedInvalidity
  rw [unfounded]
  cases facts.priorReview.terms.content.invalidUnderApplicableRule <;> rfl

namespace Examples

def base : Facts := ⟨StandardTermsReview.Examples.standard, ⟨[.ordinary], .yes⟩, []⟩
def one (feature : Feature) : Facts := { base with features := [feature] }
def two (first second : Feature) : Facts := { base with features := [first, second] }

def compareTo (relation : Comparison) : LegalPeriodComparison := ⟨relation, .yes⟩

def price (when : Comparison) (ongoing : Evidence) : Facts :=
  one (.price ⟨.yes, compareTo when, ongoing⟩)

def priceOutsideScope : Facts := { (price .below .no) with scope309 := ⟨[.commercial], .no⟩ }
def priceScopeOpen : Facts := { (price .below .no) with scope309 := ⟨[.qualifiedFinancial], .unknown⟩ }

def priceNoMaterialDeviation : Facts := {
  (price .below .no) with priorReview := { base.priorReview with relation := .neither } }

def defence : Facts := one (.paymentDefence ⟨.yes, .limited⟩)
def retention (same : Evidence) (restriction : Restriction) : Facts := one (.retention ⟨.yes, same, restriction⟩)
def setoff (undisputed final : Evidence) : Facts := one (.setoff ⟨.yes, undisputed, final⟩)

def duty (kind : PriorConduct) (required : Evidence) : Facts := one (.prerequisite ⟨kind, required, .yes⟩)

def lump (kind : LossKind) (amount : Nat) (zero lower : Evidence) : Facts :=
  one (.lumpSum ⟨kind, .yes, some amount, some 100, .yes, zero, lower⟩)

def penalty (trigger : PenaltyTrigger) (matchTrigger : Evidence := .yes) : Facts := one (.penalty ⟨trigger, .yes, matchTrigger⟩)

abbrev Record (α : Type) := StandardTerms.Record α

def noneRecorded : Record α := ⟨none, .yes⟩
def recorded (value : α) : Record α := ⟨some value, .yes⟩

def qualifyingTransit : TransitException := ⟨.tram, .yes, .yes, .yes, .yes⟩
def unfavorableTransit : TransitException := {
  qualifyingTransit with noDisadvantageComparedWithTransportConditions1970 := .no }

def approvedLottery : LotteryException := ⟨.lottery, .yes, .yes⟩
def approvedDraw : LotteryException := ⟨.prizeDraw, .yes, .yes⟩

def liability (harm : Harm) (actor : ResponsibleActor) (fault : Fault)
    (transit : Record TransitException := noneRecorded)
    (lottery : Record LotteryException := noneRecorded) : Facts :=
  one (.liability ⟨.limited, harm, actor, fault, .yes, transit, lottery⟩)

def exit (defect : Evidence) (transport : Record TransitException := noneRecorded) : Facts :=
  one (.lossOfExit ⟨.excluded, .yes, defect, transport⟩)

def claims (contract : DefectsContract) (change : DefectReferral) (extent : DefectExtent := .entire) : Facts :=
  one (.defects contract (.claims ⟨extent, change, .yes, .yes⟩))

def cureOnly (contract : DefectsContract) (construction reduction withdrawal : Evidence) : Facts :=
  one (.defects contract (.cureOnly ⟨.parts, .yes, reduction, construction, withdrawal⟩))

def expenses (contract : DefectsContract) (basis : CureExpenseBasis) (required : Evidence := .yes) : Facts :=
  one (.defects contract (.expenses ⟨basis, required, .limited⟩))

def prepayment (kind : PaymentBeforeCureKind) (unreasonable : Evidence := .unknown) : Facts :=
  one (.defects .newlyMadeGoods (.payBeforeCure ⟨kind, .yes, unreasonable⟩))

def defectNotice (hidden : Evidence) (limit : LimitationClass) (comparison : Comparison) : Facts :=
  one (.defects .works (.noticeDeadline ⟨hidden, .yes, limit, compareTo comparison⟩))

def defectLimitation (contract : DefectsContract) (limit : LimitationClass)
    (ease : Evidence) (comparison : Comparison := .unknown) : Facts :=
  one (.defects contract (.limitation ⟨limit, .yes, ease, compareTo comparison⟩))

def recurring : RecurringContract := ⟨.service, .yes, .no, .no⟩

def initial (againstTwoYears : Comparison) (contract : RecurringContract := recurring) : Facts :=
  one (.duration contract (.initialTerm ⟨.yes, compareTo againstTwoYears⟩))

def renewal (indefinite anytime : Evidence) (againstOneMonth : Comparison) : Facts :=
  one (.duration recurring (.renewal ⟨.yes, indefinite, anytime, compareTo againstOneMonth⟩))

def initialNotice (againstOneMonth : Comparison) : Facts :=
  one (.duration recurring (.initialNotice ⟨.yes, compareTo againstOneMonth⟩))

def substitution (kind : ChangeContractKind) (named release : Evidence) : Facts :=
  one (.partySubstitution ⟨kind, .yes, named, release⟩)

def agentOwn (separate : Evidence) : Facts := one (.agentOwn ⟨.yes, .yes, separate⟩)
def agentUnauthorized (beyond : Evidence) : Facts := one (.agentUnauthorized ⟨.yes, .yes, beyond⟩)

def burdenOther : Facts := one (.proofBurden ⟨.otherChange, .yes, .unknown, .unknown⟩)
def burdenUsersFacts : Facts := one (.proofBurden ⟨.usersDomain, .yes, .yes, .unknown⟩)
def burdenConfirmation (receipt signed qualified : Evidence) : Facts :=
  one (.proofBurden ⟨.confirmationOfFacts ⟨receipt, signed, qualified⟩, .yes, .unknown, .yes⟩)

def form (addressee : Addressee) (notary written text access : Evidence) : Facts :=
  one (.formalities ⟨addressee, .yes, notary, written, text, access⟩)

def court (condition : Evidence) : Facts := one (.courtRestriction ⟨.yes, condition, .yes⟩)
def instalment (reference : InstalmentBasis) (tooHigh : Evidence) : Facts := one (.instalments ⟨.yes, .yes, reference, tooHigh⟩)
def security (kind : SecurityReduction) (owed : Evidence := .yes) : Facts := one (.security ⟨.yes, owed, kind, .yes⟩)

def opposedExistingResult : Facts := {
  (price .below .no) with
  priorReview := { base.priorReview with terms := { base.priorReview.terms with content := ⟨.yes, .no⟩ } } }

end Examples

open Examples in
theorem short_price_increases_and_scope :
    (price .equal .no).hasFinding "309-1-short-increase-0" = true ∧
    (price .above .no).anyInvalidity = false ∧
    (price .below .yes).hasFinding "309-1-continuing-relationship-0" = true ∧
    (price .below .yes).anyInvalidity = false ∧
    (price .unknown .no).openFinding "309-1-short-increase-0" = true ∧
    priceOutsideScope.anyInvalidity = false ∧ priceNoMaterialDeviation.anyInvalidity = false ∧
    priceScopeOpen.openFinding "309-1-short-increase-0" = true := by decide

open Examples in
theorem defences_and_setoff_paths :
    defence.hasFinding "309-2-section320-0" = true ∧
    (retention .yes .limited).hasFinding "309-2-retention-0" = true ∧
    (retention .yes .dependsOnDefectAcknowledgment).hasFinding "309-2-defect-recognition-0" = true ∧
    (retention .no .dependsOnDefectAcknowledgment).anyInvalidity = false ∧
    (setoff .yes .no).hasFinding "309-3-undisputed-0" = true ∧
    (setoff .no .yes).hasFinding "309-3-final-0" = true ∧ (setoff .no .no).anyInvalidity = false := by decide

open Examples in
theorem reminder_and_time_allowances :
    (duty .remind .yes).hasFinding "309-4-reminder-0" = true ∧
    (duty .allowPerformance .yes).hasFinding "309-4-performance-deadline-0" = true ∧
    (duty .allowCure .yes).hasFinding "309-4-cure-deadline-0" = true ∧
    (duty .allowCure .no).anyInvalidity = false := by decide

open Examples in
theorem lump_sums_exceedance_and_both_proof_rights :
    (lump .damage 125 .yes .yes).hasFinding "309-5-excessive-0" = true ∧
    (lump .damage 100 .yes .yes).anyInvalidity = false ∧
    (lump .diminution 90 .no .yes).hasFinding "309-5-no-zero-proof-0" = true ∧
    (lump .damage 90 .yes .no).hasFinding "309-5-no-lower-proof-0" = true ∧
    (lump .damage 90 .yes .unknown).openFinding "309-5-no-lower-proof-0" = true := by decide

open Examples in
theorem penalties_for_each_named_trigger :
    (penalty .nonacceptance).hasFinding "309-6-nonacceptance-0" = true ∧
    (penalty .lateAcceptance).hasFinding "309-6-late-acceptance-0" = true ∧
    (penalty .paymentDefault).hasFinding "309-6-payment-default-0" = true ∧
    (penalty .exitingContract).hasFinding "309-6-exit-0" = true ∧
    (penalty .paymentDefault .no).anyInvalidity = false := by decide

open Examples in
theorem liability_by_harm_actor_and_fault :
    (liability .life .termsUser .negligence).hasFinding "309-7-user-0" = true ∧
    (liability .body .statutoryRepresentative .intent).hasFinding "309-7-agent-0" = true ∧
    (liability .health .performingAgent .negligence).hasFinding "309-7-agent-0" = true ∧
    (liability .other .termsUser .grossNegligence).hasFinding "309-7-user-0" = true ∧
    (liability .other .performingAgent .grossNegligence).hasFinding "309-7-agent-0" = true ∧
    (liability .other .statutoryRepresentative .negligence).anyInvalidity = false := by decide

open Examples in
theorem liabilities_and_exit_keep_distinct_exceptions :
    (liability .body .termsUser .negligence (recorded qualifyingTransit)).hasFinding "309-7-transport-0" = true ∧
    (liability .body .termsUser .negligence (recorded qualifyingTransit)).anyInvalidity = false ∧
    (liability .body .termsUser .negligence (recorded unfavorableTransit)).anyInvalidity = true ∧
    (liability .other .termsUser .grossNegligence noneRecorded (recorded approvedLottery)).hasFinding "309-7-lottery-0" = true ∧
    (liability .other .termsUser .grossNegligence noneRecorded (recorded approvedLottery)).anyInvalidity = false ∧
    (liability .health .termsUser .negligence noneRecorded (recorded approvedDraw)).anyInvalidity = true ∧
    (exit .no).hasFinding "309-8a-exit-0" = true ∧ (exit .yes).anyInvalidity = false ∧
    (exit .no (recorded qualifyingTransit)).hasFinding "309-8a-transport-0" = true ∧
    (exit .no (recorded qualifyingTransit)).anyInvalidity = false := by decide

open Examples in
theorem defect_claims_against_user_and_remedies_after_cure :
    (claims .newlyMadeGoods .exclude).hasFinding "309-8b-aa-excluded-0" = true ∧
    (claims .works .thirdPartyRight .parts).hasFinding "309-8b-aa-redirected-0" = true ∧
    (claims .works .requirePriorLitigation).hasFinding "309-8b-aa-litigation-0" = true ∧
    (claims .other .exclude).anyInvalidity = false ∧
    (cureOnly .newlyMadeGoods .no .yes .no).hasFinding "309-8b-bb-no-withdrawal-0" = true ∧
    (cureOnly .works .yes .yes .no).hasFinding "309-8b-bb-retained-remedies-0" = true ∧
    (cureOnly .newlyMadeGoods .no .yes .yes).hasFinding "309-8b-bb-retained-remedies-0" = true ∧
    (cureOnly .works .yes .no .no).hasFinding "309-8b-bb-no-reduction-0" = true ∧
    (cureOnly .works .unknown .yes .no).openFinding "309-8b-bb-no-withdrawal-0" = true := by decide

open Examples in
theorem cure_expenses_and_prepayment :
    (expenses .newlyMadeGoods .purchase439Two).hasFinding "309-8b-cc-purchase-expenses-0" = true ∧
    (expenses .newlyMadeGoods .purchase439Three).hasFinding "309-8b-cc-installation-expenses-0" = true ∧
    (expenses .works .work635Two).hasFinding "309-8b-cc-work-expenses-0" = true ∧
    (expenses .works .work635Two .no).anyInvalidity = false ∧
    (prepayment .full).hasFinding "309-8b-dd-full-0" = true ∧
    (prepayment .fraction .yes).hasFinding "309-8b-dd-disproportionate-0" = true ∧
    (prepayment .fraction .no).anyInvalidity = false ∧
    (prepayment .fraction .unknown).openFinding "309-8b-dd-disproportionate-0" = true := by decide

open Examples in
theorem defect_notification_and_limitation :
    (defectNotice .yes .section634aBuilding .below).hasFinding "309-8b-ee-hidden-defect-0" = true ∧
    (defectNotice .no .section634aBuilding .below).anyInvalidity = false ∧
    (defectNotice .yes .unknown .below).openFinding "309-8b-ee-hidden-defect-0" = true ∧
    (defectLimitation .newlyMadeGoods .section438Building .yes).hasFinding "309-8b-ff-purchase-0" = true ∧
    (defectLimitation .works .section634aBuilding .yes).hasFinding "309-8b-ff-work-0" = true ∧
    (defectLimitation .works .other .yes .below).hasFinding "309-8b-ff-year-0" = true ∧
    (defectLimitation .works .other .yes .equal).anyInvalidity = false := by decide

open Examples in
theorem recurring_terms_and_notices_distinguish_boundaries :
    (initial .above).hasFinding "309-9-initial-term-0" = true ∧
    (initial .equal).anyInvalidity = false ∧
    (initial .above ⟨.goods, .yes, .yes, .no⟩).hasFinding "309-9-bundle-0" = true ∧
    (initial .above ⟨.service, .yes, .no, .yes⟩).hasFinding "309-9-insurance-0" = true ∧
    (initial .above ⟨.service, .yes, .no, .yes⟩).anyInvalidity = false ∧
    (renewal .no .yes .equal).hasFinding "309-9-renewal-fixed-0" = true ∧
    (renewal .yes .no .equal).hasFinding "309-9-renewal-no-anytime-0" = true ∧
    (renewal .yes .yes .above).hasFinding "309-9-renewal-notice-0" = true ∧
    (renewal .yes .yes .equal).hasFinding "309-9-renewal-exception-0" = true ∧
    (renewal .yes .yes .equal).anyInvalidity = false ∧
    (renewal .yes .yes .unknown).openFinding "309-9-renewal-exception-0" = true ∧
    (initialNotice .above).hasFinding "309-9-initial-notice-0" = true ∧
    (initialNotice .equal).anyInvalidity = false := by decide

open Examples in
theorem substitution_and_agent_liability :
    (substitution .purchase .no .no).hasFinding "309-10-substitution-0" = true ∧
    (substitution .loan .yes .no).hasFinding "309-10-named-0" = true ∧
    (substitution .service .no .yes).hasFinding "309-10-exit-0" = true ∧
    (substitution .works .unknown .no).openFinding "309-10-substitution-0" = true ∧
    (substitution .other .no .no).anyInvalidity = false ∧
    (agentOwn .no).hasFinding "309-11-own-0" = true ∧ (agentOwn .yes).anyInvalidity = false ∧
    (agentUnauthorized .yes).hasFinding "309-11-unauthorized-0" = true ∧
    (agentUnauthorized .no).anyInvalidity = false := by decide

open Examples in
theorem burden_of_proof_and_receipt_acknowledgment :
    burdenOther.hasFinding "309-12-general-0" = true ∧ burdenUsersFacts.hasFinding "309-12-users-domain-0" = true ∧
    (burdenConfirmation .no .yes .yes).hasFinding "309-12-confirmation-0" = true ∧
    (burdenConfirmation .yes .no .no).hasFinding "309-12-confirmation-0" = true ∧
    (burdenConfirmation .yes .yes .no).hasFinding "309-12-signed-receipt-0" = true ∧
    (burdenConfirmation .yes .no .yes).hasFinding "309-12-qualified-receipt-0" = true ∧
    (burdenConfirmation .yes .no .yes).anyInvalidity = false ∧
    (burdenConfirmation .yes .unknown .no).openFinding "309-12-confirmation-0" = true := by decide

open Examples in
theorem formalities_and_access_to_court :
    (form .user .yes .yes .yes .no).hasFinding "309-13-written-0" = true ∧
    (form .user .yes .no .yes .no).anyInvalidity = false ∧
    (form .user .no .no .yes .no).hasFinding "309-13-text-0" = true ∧
    (form .thirdParty .no .no .no .yes).hasFinding "309-13-receipt-0" = true ∧
    (court .yes).hasFinding "309-14-prior-dispute-resolution-0" = true ∧
    (court .no).anyInvalidity = false := by decide

open Examples in
theorem instalments_and_security_in_works_contracts :
    (instalment .section632a .yes).hasFinding "309-15a-632a-0" = true ∧
    (instalment .section650m .yes).hasFinding "309-15a-650m-0" = true ∧
    (instalment .section650m .no).anyInvalidity = false ∧
    (instalment .section650m .unknown).openFinding "309-15a-650m-0" = true ∧
    (security .noneRequired).hasFinding "309-15b-omitted-0" = true ∧
    (security .insufficient).hasFinding "309-15b-reduced-0" = true ∧
    (security .insufficient .no).anyInvalidity = false := by decide

open Examples in
theorem clause_failure_is_transferred_without_overwriting_conflict :
    (price .below .no).linkedTerms.any (·.hasEffect .contractSurvives) = true ∧
    (price .above .no).linkedTerms.isNone = true ∧
    opposedExistingResult.anyInvalidity = true ∧ opposedExistingResult.linkedTerms.isNone = true ∧
    (two (.setoff ⟨.yes, .yes, .no⟩) (.penalty ⟨.paymentDefault, .yes, .yes⟩)).hasFinding "309-3-undisputed-0" = true ∧
    (two (.setoff ⟨.yes, .yes, .no⟩) (.penalty ⟨.paymentDefault, .yes, .yes⟩)).hasFinding "309-6-payment-default-1" = true := by decide

private def exampleCase (id description : String) (facts : Facts) (link : Bool := false) : PackageCase :=
  let findings := facts.rules.map (Branch.map Effect.render)
  let linked := if link then facts.linkedTerms.toList.flatMap (fun terms =>
    terms.repairRules.map (Branch.map StandardTerms.Effect.render)) else []
  let conflicting := if facts.anyInvalidity && facts.priorReview.terms.content.invalidUnderApplicableRule == .no then
    [Premise.mk "Vorliegende Gegenbeurteilung widerspricht dem gestützten Unwirksamkeitsbefund nach § 309"
      .disputed .casePremise []] else []
  { id, description, findings := findings ++ linked, asOf := some facts.priorReview.terms.asOf,
    premises := conflicting }

open Examples in
def package : Package := {
  id := "standard-terms-strict-review"
  title := "Klauselverbote ohne Wertungsmöglichkeit (§ 309 BGB)"
  cases := [
    exampleCase "GS-price-four-months" "Die Klausel erlaubt eine Preiserhöhung. Die Lieferung soll genau an der gesetzlich bestimmten Viermonatsgrenze erfolgen." (price .equal .no) true,
    exampleCase "GS-price-after-four-months" "Die Leistung ist erst nach der Viermonatsgrenze geschuldet." (price .above .no),
    exampleCase "GS-price-continuing" "Die Lieferung innerhalb der Viermonatsgrenze gehört zu einem Dauerschuldverhältnis." (price .below .yes),
    exampleCase "GS-price-time-open" "Die zeitliche Einordnung der Lieferfälligkeit zur Viermonatsgrenze ist offen." (price .unknown .no),
    exampleCase "GS-price-b2b-excluded" "Nach gesonderter Prüfung von § 310 ist § 309 im Unternehmerverkehr nicht unmittelbar anwendbar." priceOutsideScope,
    exampleCase "GS-price-scope-open" "Ob § 309 in dieser Vertragskonstellation unmittelbar anwendbar ist, bleibt offen." priceScopeOpen,
    exampleCase "GS-price-no-material-change" "Im konkreten Zuschnitt liegt keine von Rechtsvorschriften abweichende oder sie ergänzende Bestimmung vor." priceNoMaterialDeviation,
    exampleCase "GS-section320" "Der Vertragspartner hat ein Leistungsverweigerungsrecht aus § 320. Die Klausel schränkt es ein." defence,
    exampleCase "GS-retention" "Das Zurückbehaltungsrecht des Vertragspartners beruht auf demselben Vertrag. Die Klausel beschränkt es." (retention .yes .limited),
    exampleCase "GS-retention-acknowledgment" "Die Klausel bindet die Ausübung des Zurückbehaltungsrechts wegen dieses Vertrags an eine Mängelanerkennung des Verwenders." (retention .yes .dependsOnDefectAcknowledgment),
    exampleCase "GS-retention-other-contract" "Der maßgebliche Anspruch beruht auf einem anderen Vertragsverhältnis." (retention .no .dependsOnDefectAcknowledgment),
    exampleCase "GS-setoff-undisputed" "Die AGB schließen eine Aufrechnung mit einer unbestrittenen Forderung aus." (setoff .yes .no),
    exampleCase "GS-setoff-final" "Die Aufrechnung mit einer rechtskräftig festgestellten Forderung ist ausgeschlossen." (setoff .no .yes),
    exampleCase "GS-setoff-disputed" "Die vom Verbot erfasste Forderung ist bestritten und nicht rechtskräftig festgestellt." (setoff .no .no),
    exampleCase "GS-reminder-relief" "Die Klausel entbindet den Verwender von einer gesetzlich gebotenen Mahnung." (duty .remind .yes),
    exampleCase "GS-performance-period-relief" "Die Klausel entbindet den Verwender von der gesetzlich gebotenen Fristsetzung zur Leistung." (duty .allowPerformance .yes),
    exampleCase "GS-cure-period-relief" "Die Klausel entbindet den Verwender von der gesetzlich gebotenen Fristsetzung zur Nacherfüllung." (duty .allowCure .yes),
    exampleCase "GS-cure-period-not-required" "Nach den einschlägigen gesetzlichen Voraussetzungen besteht die bezeichnete Obliegenheit in diesem Fall nicht." (duty .allowCure .no),
    exampleCase "GS-lump-excess" "Die Schadenspauschale beträgt 125 Geldeinheiten. Nach gewöhnlichem Verlauf sind 100 Geldeinheiten rechtlich bestimmt." (lump .damage 125 .yes .yes),
    exampleCase "GS-lump-at-ordinary-loss" "Die Pauschale entspricht dem gewöhnlich erwarteten Schaden. Beide Nachweise sind ausdrücklich eröffnet." (lump .damage 100 .yes .yes),
    exampleCase "GS-lump-no-zero-proof" "Für die Wertminderung wird die Pauschale verlangt. Der Nachweis, dass keine Wertminderung eingetreten ist, ist ausdrücklich nicht eröffnet." (lump .diminution 90 .no .yes),
    exampleCase "GS-lump-no-lower-proof" "Bei der Schadenspauschale fehlt die ausdrückliche Gestattung des Nachweises eines wesentlich niedrigeren Schadens." (lump .damage 90 .yes .no),
    exampleCase "GS-lump-proof-open" "Ob die Klausel den Nachweis wesentlich niedrigerer Schäden ausdrücklich eröffnet, bleibt offen." (lump .damage 90 .yes .unknown),
    exampleCase "GS-penalty-nonacceptance" "Bei Nichtabnahme ist dem Verwender eine Vertragsstrafe versprochen." (penalty .nonacceptance),
    exampleCase "GS-penalty-late-acceptance" "Bei verspäteter Abnahme ist eine Vertragsstrafe zugunsten des Verwenders versprochen." (penalty .lateAcceptance),
    exampleCase "GS-penalty-payment-default" "Die Klausel knüpft die Vertragsstrafe an Zahlungsverzug." (penalty .paymentDefault),
    exampleCase "GS-penalty-exit" "Die Klausel verlangt eine Vertragsstrafe für die Lösung des anderen Teils vom Vertrag." (penalty .exitingContract),
    exampleCase "GS-penalty-other-trigger" "Die Pauschalsanktion knüpft nicht an den hier untersuchten Tatbestand des Zahlungsverzugs an." (penalty .paymentDefault .no),
    exampleCase "GS-liability-life-user" "Die Haftungsgrenze betrifft Lebensverletzung infolge fahrlässiger Pflichtverletzung des Verwenders." (liability .life .termsUser .negligence),
    exampleCase "GS-liability-body-representative" "Die Haftungsgrenze betrifft Körperverletzung durch vorsätzliche Pflichtverletzung des gesetzlichen Vertreters." (liability .body .statutoryRepresentative .intent),
    exampleCase "GS-liability-health-agent" "Die Haftungsgrenze betrifft Gesundheitsverletzung durch fahrlässige Pflichtverletzung eines Erfüllungsgehilfen." (liability .health .performingAgent .negligence),
    exampleCase "GS-liability-other-user" "Für einen sonstigen Schaden wird die Haftung bei grober Fahrlässigkeit des Verwenders begrenzt." (liability .other .termsUser .grossNegligence),
    exampleCase "GS-liability-other-agent" "Die Haftung für einen sonstigen Schaden infolge grober Fahrlässigkeit des Erfüllungsgehilfen wird begrenzt." (liability .other .performingAgent .grossNegligence),
    exampleCase "GS-liability-other-simple-fault" "Ein sonstiger Schaden beruht auf einfacher Fahrlässigkeit des gesetzlichen Vertreters." (liability .other .statutoryRepresentative .negligence),
    exampleCase "GS-liability-transit-privileged" "Die Haftungsbeschränkung steht in genehmigten Straßenbahnbedingungen. Der Fahrgast wird gegenüber der einschlägigen Verordnung von 1970 nicht benachteiligt." (liability .body .termsUser .negligence (recorded qualifyingTransit)),
    exampleCase "GS-liability-transit-disadvantage" "Die Verkehrsbedingung benachteiligt den Fahrgast gegenüber der einschlägigen Verordnung." (liability .body .termsUser .negligence (recorded unfavorableTransit)),
    exampleCase "GS-liability-lottery" "Der sonstige Schaden betrifft eine Haftungsbeschränkung in einem staatlich genehmigten Lotterievertrag." (liability .other .termsUser .grossNegligence noneRecorded (recorded approvedLottery)),
    exampleCase "GS-liability-draw-personal-injury" "Der Vertrag ist eine staatlich genehmigte Ausspielung. Die Haftungsbeschränkung betrifft eine fahrlässig verursachte Gesundheitsverletzung." (liability .health .termsUser .negligence noneRecorded (recorded approvedDraw)),
    exampleCase "GS-defectless-breach-exit" "Bei einer vom Verwender zu vertretenden Pflichtverletzung außerhalb des Mängelregimes wird das Lösungsrecht ausgeschlossen." (exit .no),
    exampleCase "GS-defect-breach-exit" "Die Pflichtverletzung besteht in einem Mangel der Kaufsache oder des Werks." (exit .yes),
    exampleCase "GS-exit-transit" "Die Voraussetzungen der verwiesenen Verkehrsausnahme sind auch für diese Beschränkung des Lösungsrechts festgestellt." (exit .no (recorded qualifyingTransit)),
    exampleCase "GS-defect-claims-excluded" "Bei Lieferung neu hergestellter Sachen schließt die AGB-Klausel Mängelansprüche gegen den Verwender aus." (claims .newlyMadeGoods .exclude),
    exampleCase "GS-defect-referral" "Für Teile der Werkleistung beschränkt die Klausel den Vertragspartner auf die Gewährung von Ansprüchen gegen Dritte." (claims .works .thirdPartyRight .parts),
    exampleCase "GS-defect-prior-litigation" "Die Klausel verlangt vorherige gerichtliche Inanspruchnahme eines Dritten wegen eines Mangels der Werkleistung." (claims .works .requirePriorLitigation),
    exampleCase "GS-defect-used-goods" "Die Vereinbarung betrifft einen Gegenstand außerhalb des geprüften Bereichs neu hergestellter Sachen und Werkleistungen." (claims .other .exclude),
    exampleCase "GS-cure-only-purchase-no-withdrawal" "Die Ansprüche sind auf Nacherfüllung beschränkt. Der Käufer behält nach dem Fehlschlagen nur die Minderung." (cureOnly .newlyMadeGoods .no .yes .no),
    exampleCase "GS-cure-only-construction" "Die Mängelhaftung betrifft eine Bauleistung. Bei Fehlschlagen ist die Minderung ausdrücklich vorbehalten." (cureOnly .works .yes .yes .no),
    exampleCase "GS-cure-only-choice-reserved" "Außerhalb einer Bauleistung sind Minderung und Rücktritt nach Wahl des Vertragspartners für Fehlschlagen ausdrücklich vorbehalten." (cureOnly .newlyMadeGoods .no .yes .yes),
    exampleCase "GS-cure-only-construction-no-reduction" "Auch bei der Bauleistung fehlt die ausdrückliche Minderung nach erfolgloser Nacherfüllung." (cureOnly .works .yes .no .no),
    exampleCase "GS-cure-only-construction-open" "Ein Rücktrittsrecht ist nicht vorbehalten. Ob eine Bauleistung betroffen ist, ist offen." (cureOnly .works .unknown .yes .no),
    exampleCase "GS-cure-expenses-purchase" "Die Pflicht zur Tragung der erforderlichen Transportkosten nach § 439 Abs. 2 wird beschränkt." (expenses .newlyMadeGoods .purchase439Two),
    exampleCase "GS-cure-expenses-installation" "Die Pflicht zum Ersatz erforderlicher Ausbau- und Einbauaufwendungen nach § 439 Abs. 3 wird beschränkt." (expenses .newlyMadeGoods .purchase439Three),
    exampleCase "GS-cure-expenses-work" "Eine Pflicht nach § 635 Abs. 2 bei Nacherfüllung eines Werks wird beschränkt." (expenses .works .work635Two),
    exampleCase "GS-cure-expenses-not-owed" "Die konkret bezeichnete gesetzliche Pflicht zur Tragung dieser Aufwendungen besteht im Fall nicht." (expenses .works .work635Two .no),
    exampleCase "GS-cure-pay-all" "Verwender will Nacherfüllung erst nach Zahlung des vollständigen Entgelts erbringen." (prepayment .full),
    exampleCase "GS-cure-pay-disproportionate" "Der vor Nacherfüllung verlangte Teil des Entgelts ist angesichts des Mangels unverhältnismäßig hoch." (prepayment .fraction .yes),
    exampleCase "GS-cure-pay-proportionate" "Der einbehaltene Anteil ist im Verhältnis zum Mangel nicht unverhältnismäßig hoch." (prepayment .fraction .no),
    exampleCase "GS-cure-pay-open" "Die Höhe des vorab verlangten Anteils im Verhältnis zum Mangel ist ungeklärt." (prepayment .fraction .unknown),
    exampleCase "GS-notice-hidden-defect" "Für einen nicht offensichtlichen Mangel ist die Anzeigefrist kürzer als die im Fall nach Buchst. b Doppelbuchst. ff zulässige Frist." (defectNotice .yes .section634aBuilding .below),
    exampleCase "GS-notice-obvious-defect" "Die Anzeigefrist betrifft einen offensichtlichen Mangel." (defectNotice .no .section634aBuilding .below),
    exampleCase "GS-notice-limit-open" "Die zulässige Verjährungsfrist als gesetzlicher Bezugsmaßstab ist ungeklärt." (defectNotice .yes .unknown .below),
    exampleCase "GS-limitation-purchase-building" "Das gesetzliche Regime nach § 438 Abs. 1 Nr. 2 ist belegt. Die Klausel erleichtert die Verjährung." (defectLimitation .newlyMadeGoods .section438Building .yes),
    exampleCase "GS-limitation-work-building" "Die Mängelhaftung fällt unter § 634a Abs. 1 Nr. 2. Die Klausel erleichtert die Verjährung." (defectLimitation .works .section634aBuilding .yes),
    exampleCase "GS-limitation-under-year" "In einem sonstigen Fall bewirkt die Klausel eine Frist unter einem Jahr ab gesetzlichem Verjährungsbeginn." (defectLimitation .works .other .yes .below),
    exampleCase "GS-limitation-exact-year" "In einem sonstigen Fall beträgt die Frist genau ein Jahr ab gesetzlichem Verjährungsbeginn." (defectLimitation .works .other .yes .equal),
    exampleCase "GS-duration-two-years" "Bei regelmäßigen Dienstleistungen bindet die anfängliche Laufzeit genau zwei Jahre." (initial .equal),
    exampleCase "GS-duration-over-two" "Bei regelmäßigen Dienstleistungen bindet die anfängliche Laufzeit mehr als zwei Jahre." (initial .above),
    exampleCase "GS-duration-bundled-goods" "Die Vertragsdauer betrifft die Lieferung zusammengehörig verkaufter Sachen." (initial .above ⟨.goods, .yes, .yes, .no⟩),
    exampleCase "GS-duration-insurance" "Die Regelung der Laufzeit betrifft einen Versicherungsvertrag." (initial .above ⟨.service, .yes, .no, .yes⟩),
    exampleCase "GS-renewal-fixed" "Der Vertrag verlängert sich stillschweigend bindend auf bestimmte Zeit." (renewal .no .yes .equal),
    exampleCase "GS-renewal-no-anytime" "Die Klausel verlängert den Vertrag unbefristet, erlaubt Kündigung aber nur in besonderen Zeitfenstern." (renewal .yes .no .equal),
    exampleCase "GS-renewal-notice-long" "Die Verlängerung ist unbefristet, die Kündigungsfrist nach Verlängerung beträgt aber mehr als einen Monat." (renewal .yes .yes .above),
    exampleCase "GS-renewal-exception" "Der Vertrag verlängert sich auf unbestimmte Zeit mit jederzeitiger Kündigung bei Frist von genau einem Monat." (renewal .yes .yes .equal),
    exampleCase "GS-renewal-notice-open" "Die rechtlich wirksame Kündigungsfrist nach Verlängerung bleibt ungeklärt." (renewal .yes .yes .unknown),
    exampleCase "GS-initial-notice-long" "Vor Ablauf der ersten Bindungsdauer muss der andere Teil mit mehr als einem Monat Frist kündigen." (initialNotice .above),
    exampleCase "GS-initial-notice-month" "Vor Ablauf der ersten Bindungsdauer beträgt die Kündigungsfrist genau einen Monat." (initialNotice .equal),
    exampleCase "GS-substitution-none" "Ein unbenannter Dritter kann die Vertragsstellung des Verkäufers übernehmen. Ein Lösungsrecht fehlt." (substitution .purchase .no .no),
    exampleCase "GS-substitution-named" "Im Darlehensvertrag ist der mögliche neue Vertragspartner namentlich bezeichnet." (substitution .loan .yes .no),
    exampleCase "GS-substitution-exit" "Der Dienstvertrag räumt dem anderen Teil ein Lösungsrecht beim Vertragspartnerwechsel ein." (substitution .service .no .yes),
    exampleCase "GS-substitution-name-open" "Beim Werkvertrag fehlt ein Lösungsrecht. Ob der Dritte namentlich bezeichnet ist, bleibt offen." (substitution .works .unknown .no),
    exampleCase "GS-substitution-other" "Die Klausel betrifft einen Vertrag außerhalb der vier in Nr. 10 genannten Typen." (substitution .other .no .no),
    exampleCase "GS-agent-own-no-declaration" "Die Klausel begründet die Eigenhaftung des Abschlussvertreters, dessen ausdrückliche und gesonderte Erklärung fehlt." (agentOwn .no),
    exampleCase "GS-agent-own-separate-declaration" "Der Vertreter hat sich ausdrücklich in einer gesonderten Erklärung verpflichtet." (agentOwn .yes),
    exampleCase "GS-agent-unauthorized-excess" "Der vollmachtlose Vertreter soll über § 179 hinaus haften." (agentUnauthorized .yes),
    exampleCase "GS-agent-unauthorized-no-excess" "Die Haftung des vollmachtlosen Vertreters geht im Fall nicht über § 179 hinaus." (agentUnauthorized .no),
    exampleCase "GS-proof-general" "Auf andere Weise als durch die beiden Beispiele ändert die Klausel die Beweislast zum Nachteil des Vertragspartners." burdenOther,
    exampleCase "GS-proof-users-domain" "Der Vertragspartner soll die Umstände aus der Verantwortungssphäre des Verwenders beweisen." burdenUsersFacts,
    exampleCase "GS-proof-not-receipt" "Eine gesondert abgegebene Erklärung bestätigt andere Tatsachen als einen Empfang und benachteiligt den Vertragspartner beim Beweis." (burdenConfirmation .no .yes .yes),
    exampleCase "GS-proof-receipt-nonseparate" "Das die Beweislast ändernde Empfangsbekenntnis ist weder gesondert unterschrieben noch mit gesonderter qualifizierter Signatur versehen." (burdenConfirmation .yes .no .no),
    exampleCase "GS-proof-receipt-signed" "Das Empfangsbekenntnis ist gesondert unterschrieben." (burdenConfirmation .yes .yes .no),
    exampleCase "GS-proof-receipt-qualified" "Das Empfangsbekenntnis trägt eine gesonderte qualifizierte elektronische Signatur." (burdenConfirmation .yes .no .yes),
    exampleCase "GS-proof-receipt-signature-open" "Eine gesonderte qualifizierte elektronische Signatur fehlt. Ob das Bekenntnis gesondert unterschrieben ist, bleibt offen." (burdenConfirmation .yes .unknown .no),
    exampleCase "GS-form-notarized-written" "Für den gesetzlich beurkundungsbedürftigen Vertrag fordert die Klausel für Erklärungen eine strengere Form als Schriftform." (form .user .yes .yes .yes .no),
    exampleCase "GS-form-notarized-permitted-written" "Bei gesetzlich beurkundungsbedürftigem Vertrag verlangt die Klausel für Erklärungen Schriftform." (form .user .yes .no .yes .no),
    exampleCase "GS-form-voluntary-notary" "Der Vertrag war freiwillig notariell beurkundet. Die Klausel verlangt eine strengere Form als Textform." (form .user .no .no .yes .no),
    exampleCase "GS-form-special-receipt-third" "Eine gegenüber einem Dritten abzugebende Anzeige bedarf nach der Klausel besonderer Zugangsvorkehrungen." (form .thirdParty .no .no .no .yes),
    exampleCase "GS-court-required-settlement" "Der andere Teil kann Ansprüche gegen den Verwender erst nach einem außergerichtlichen Einigungsversuch gerichtlich geltend machen." (court .yes),
    exampleCase "GS-court-voluntary-settlement" "Die außergerichtliche Streitbeilegung bleibt freiwillig. Gerichtliche Geltendmachung hängt von ihrem Versuch nicht ab." (court .no),
    exampleCase "GS-instalment-632a" "Die werkvertragliche Abschlagsklausel setzt für eine Teilleistung einen wesentlich höheren Abschlag als § 632a Abs. 1 an." (instalment .section632a .yes),
    exampleCase "GS-instalment-650m" "Die Klausel setzt einen wesentlich höheren Abschlag als nach § 650m Abs. 1 an." (instalment .section650m .yes),
    exampleCase "GS-instalment-within-limit" "Der Abschlag liegt im gesetzlich beurteilten Rahmen. Eine wesentliche Überschreitung ist ausgeschlossen." (instalment .section650m .no),
    exampleCase "GS-instalment-value-open" "Ob der Abschlag die einschlägige gesetzliche Höhe wesentlich überschreitet, bleibt offen." (instalment .section650m .unknown),
    exampleCase "GS-security-waived" "Die Klausel hebt die Pflicht zur Sicherheitsleistung nach § 650m Abs. 2 auf." (security .noneRequired),
    exampleCase "GS-security-reduced" "Die Klausel ermäßigt die nach § 650m Abs. 2 geschuldete Sicherheit." (security .insufficient),
    exampleCase "GS-security-not-owed" "Die konkret vorausgesetzte gesetzliche Pflicht aus § 650m Abs. 2 besteht im Fall nicht." (security .insufficient .no),
    exampleCase "GS-opposed-result" "Der gestützten Unwirksamkeit nach § 309 steht ein zunächst als rechtswirksam eingeordneter Klauselbefund entgegen." opposedExistingResult true,
    exampleCase "GS-multiple-prohibitions" "Die geprüfte Klausel enthält ein Aufrechnungsverbot für unbestrittene Forderungen und zugleich eine Vertragsstrafe bei Zahlungsverzug."
      (two (.setoff ⟨.yes, .yes, .no⟩) (.penalty ⟨.paymentDefault, .yes, .yes⟩)) ] }

end GermanLegalLean.BGB.StandardTermsStrictReview
