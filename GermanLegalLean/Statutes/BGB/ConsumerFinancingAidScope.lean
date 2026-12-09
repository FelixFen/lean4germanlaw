import GermanLegalLean.Statutes.BGB.ConsumerLoanScope

namespace GermanLegalLean.BGB.ConsumerFinancingAidScope

open AvoidanceGrounds (Moment Observation)
open ConsumerLoanScope (Assessment)

abbrev LoanContext := ConsumerLoanScope.Context
open LoanObligations (LoanRef)

abbrev generalSource := "bgb.506.1.1.ordinary-financing-aids-and-limited-extension"
abbrev securitySource := "bgb.506.1.2.1.ground-lien-or-real-charge-exclusion"
abbrev landPurposeSource := "bgb.506.1.2.2.land-title-purpose-exclusion"
abbrev priorDebtSource := "bgb.506.1.2.3.interest-free-deferral-of-an-existing-claim"
abbrev debitSource := "bgb.506.1.2.4.qualifying-deferred-debit-card"
abbrev merchantSource := "bgb.506.1.2.5.qualifying-merchant-deferral"
abbrev largeMerchantSource := "bgb.506.1.3.special-limit-for-large-distance-service-provider"
abbrev landSource := "bgb.506.1a.1.paid-land-related-financing-aid"
abbrev deemedPaidSource := "bgb.506.1a.2.security-condition-for-unpaid-deferral"
abbrev useSource := "bgb.506.2.1.use-agreements-deemed-financing-aids"
abbrev useDutySource := "bgb.506.2.1.1.consumer-purchase-obligation"
abbrev useRightSource := "bgb.506.2.1.1a.consumer-purchase-right"
abbrev useDemandSource := "bgb.506.2.1.2.trader-may-demand-purchase"
abbrev useValueSource := "bgb.506.2.1.3.consumer-guarantees-specific-terminal-value"
abbrev useExclusionSource := "bgb.506.2.2.specific-prepayment-rules-excluded-for-terminal-value"
abbrev instalmentSource := "bgb.506.3.additional-rules-for-specific-supply-by-instalments"
abbrev generalExclusionSource := "bgb.506.4.limited-incorporation-of-section-491-exclusions"
abbrev amountSource := "bgb.506.5.substitution-for-net-loan-amount"

private def fact (s label : String) (e : Evidence) : Guard := .fact label e [s]

inductive Kind where
  | deferral (legallyGrantsDeferral : Evidence)
  | otherAid (legallyGrantsOtherFinancing : Evidence)
  | objectUse | unrelated | unknown | disputed
  deriving Repr

inductive UseClause where
  | consumerMustAcquire | consumerMayAcquire | traderMayDemand | terminalValue
  deriving Repr

def UseClause.source : UseClause → String
  | .consumerMustAcquire => useDutySource | .consumerMayAcquire => useRightSource
  | .traderMayDemand => useDemandSource | .terminalValue => useValueSource

def UseClause.label : UseClause → String
  | .consumerMustAcquire => "Eine vereinbarte Erwerbspflicht des Verbrauchers ist belegt."
  | .consumerMayAcquire => "Ein vereinbartes Erwerbsrecht des Verbrauchers ist belegt."
  | .traderMayDemand => "Ein vereinbartes Erwerbsverlangen des Unternehmers ist belegt."
  | .terminalValue => "Ein vertragliches Einstehen für einen bestimmten Wert bei Vertragsende ist belegt."

structure UseAgreement where
  reference : LoanRef
  object : String
  sameContractActuallyConcernsUse : Evidence := .unknown
  consumerMustAcquire : Evidence := .unknown
  consumerMayAcquire : Evidence := .unknown
  traderMayDemand : Evidence := .unknown
  consumerGuaranteesDeterminedTerminalValue : Evidence := .unknown
  deriving Repr

def UseAgreement.clause (u : UseAgreement) (c : LoanContext) (which : UseClause) : Guard :=
  c.sameLoan u.reference which.source "Objektnutzungsvertrag" (.all [
    .check "Das für die vereinbarte Nutzung erfasste Objekt ist bezeichnet" !u.object.isEmpty,
    fact useSource "Genau dieser Vertrag gestattet dem Verbraucher die Nutzung des bezeichneten Objekts"
      u.sameContractActuallyConcernsUse,
    fact which.source which.label (match which with
      | .consumerMustAcquire => u.consumerMustAcquire | .consumerMayAcquire => u.consumerMayAcquire
      | .traderMayDemand => u.traderMayDemand | .terminalValue => u.consumerGuaranteesDeterminedTerminalValue)])

structure PriorClaim where
  reference : LoanRef
  claim : String
  arose : Observation
  isThisPreexistingClaimBeingDeferred : Evidence := .unknown
  precededDeferralAtSharedTime : Evidence := .unknown
  deriving Repr

def PriorClaim.scope (d : PriorClaim) (c : LoanContext) : Guard :=
  c.sameLoan d.reference priorDebtSource "Forderung der Stundung" (
    if c.relevantTimeEstablished != .yes then
      fact priorDebtSource "Der tatsächliche maßgebliche Zeitpunkt der Stundung ist nicht geklärt"
        (if c.relevantTimeEstablished == .disputed then .disputed else .unknown)
    else .all [
      .check "Bereits bestehende Forderung ist bezeichnet" !d.claim.isEmpty,
      d.arose.seen c.atTime "Die zu stundende Forderung ist spätestens bei dieser Stundung entstanden" [priorDebtSource],
      (match d.arose.when? with
       | some atTime =>
         if c.atTime.noLaterThan atTime then
           fact priorDebtSource "Die Forderung bestand bereits vor der Stundung innerhalb derselben Zeitmarke"
             d.precededDeferralAtSharedTime
         else .top
       | none => fact priorDebtSource "Entstehungszeit der gestundeten Forderung ist offen" .unknown),
      fact priorDebtSource "Gegenstand der Stundung ist genau diese schon bestehende Forderung" d.isThisPreexistingClaimBeingDeferred])

structure PaymentWindow where
  days : Nat
  legallyMaximumFullPaymentFromRelevantSupplyOrProvision : Evidence := .unknown
  deriving Repr

def PaymentWindow.atMost (w : PaymentWindow) (n : Nat) (src : String) : Guard :=
  let properlyMeasured := fact src "Angegeben ist die rechtliche Höchstfrist zur vollständigen Zahlung ab Lieferung, Leistung oder Bereitstellung"
    w.legallyMaximumFullPaymentFromRelevantSupplyOrProvision
  .all [properlyMeasured,
    if properlyMeasured.established then
      .check s!"Zahlungsfrist von {w.days} Tagen überschreitet {n} Tage nicht" (w.days ≤ n)
    else .top]

structure DebitCard where
  reference : LoanRef
  card : String
  issuesDeferredDebitCard : Evidence := .unknown
  providesThroughCreditOrPaymentInstitution : Evidence := .unknown
  repaymentAfterFunds : Option PaymentWindow := none
  interestFree : Evidence := .unknown
  onlyLowPaymentServiceFees : Evidence := .unknown
  deriving Repr

def DebitCard.scope (d : DebitCard) (c : LoanContext) : Guard :=
  c.sameLoan d.reference debitSource "Debitkartenvertrag" (.all [
    .check "Geprüfte Debitkarte ist bezeichnet" !d.card.isEmpty,
    fact debitSource "Der Vertrag gibt eine Debitkarte mit Zahlungsaufschub aus" d.issuesDeferredDebitCard,
    fact debitSource "Ein Kredit- oder Zahlungsinstitut stellt gerade diese Karte bereit"
      d.providesThroughCreditOrPaymentInstitution,
    (match d.repaymentAfterFunds with
     | some w => w.atMost 40 debitSource
     | none => fact debitSource "Höchstfrist ab Bereitstellung der Geldmittel ist offen" .unknown),
    fact debitSource "Der konkrete Kartenvertrag ist zinsfrei" d.interestFree,
    fact debitSource "Für die Zahlungsdienstleistung fallen nur rechtlich geringe Entgelte an"
      d.onlyLowPaymentServiceFees])

structure DistanceService where
  facts : ConsumerContractScope.Facts
  isThisSupplyWhenContractIsDistance : Evidence := .unknown
  deriving Repr

structure OnlineRestriction where
  qualifiesAsMicroSmallOrMediumUnderRecommendation : Evidence := .unknown
  providesCoveredInformationSocietyService : Evidence := .unknown
  serviceDistance : Assessment DistanceService := .unknown
  deriving Repr

structure MerchantDeferral where
  reference : LoanRef
  underlyingSupply : String
  suppliesGoodsOrServicesHimself : Evidence := .unknown
  noThirdPersonGrantsTheFinancing : Evidence := .unknown
  suppliesThisAndDirectlyGrantsTheDeferral : Evidence := .unknown
  paymentAfterSupply : Option PaymentWindow := none
  legallyOnlyLimitedDefaultCostsArePossible : Evidence := .unknown
  online : OnlineRestriction := {}
  noThirdPersonAcquiresThisFinancing : Evidence := .unknown
  deriving Repr

def MerchantDeferral.largeDistance (m : MerchantDeferral) (c : LoanContext) : Guard :=
  let src := largeMerchantSource
  c.sameLoan m.reference src "Versorgungs- und Fernabsatzakte" (.all [
    .deny (fact src "Der Unternehmer erfüllt den Begriff eines Kleinstunternehmens, kleinen oder mittleren Unternehmens"
      m.online.qualifiesAsMicroSmallOrMediumUnderRecommendation),
    fact src "Der Unternehmer bietet hier einen Dienst der Informationsgesellschaft im Richtliniensinn an"
      m.online.providesCoveredInformationSocietyService,
    m.online.serviceDistance.guard src "Fernabsatzvertrag nach § 312c gerade über diesen Dienst" (fun d =>
      let contract := d.facts.contract
      if contract.id != m.underlyingSupply || contract.business != m.reference.lender ||
          contract.customer != m.reference.borrower then
        fact src "Fernabsatzbelege betreffen einen anderen Liefer- oder Dienstleistungsvertrag" .unknown
      else
        match c.evaluationMark with
        | none => fact src "Gemeinsamer zeitlicher Horizont der Akten ist offen" .unknown
        | some horizon =>
          if d.facts.asOf > horizon then
            fact src "Zur historischen Bewertung fehlt eine zeitlich bis dahin abgegrenzte Vertriebsakte" .unknown
          else if contract.atTime > d.facts.asOf then
            fact src "Vertriebsakte setzt eine jenseits ihres eigenen Horizonts liegende Vertriebsmarke voraus"
              (if contract.concluded == .yes then .disputed else .unknown)
          else .all [d.facts.base,
            fact src "Dieser Fernabsatzvertrag ist dem angebotenen Informationsgesellschaftsdienst zugeordnet"
              d.isThisSupplyWhenContractIsDistance, d.facts.distanceForScope])])

def MerchantDeferral.qualified (m : MerchantDeferral) (c : LoanContext) : Guard :=
  c.sameLoan m.reference merchantSource "Zahlungsaufschub des Lieferanten" (.all [
    .check "Erfasste Leistung oder Ware ist über ihren Liefervertrag bezeichnet" !m.underlyingSupply.isEmpty,
    fact merchantSource "Derselbe Unternehmer liefert die Ware oder erbringt die Leistung" m.suppliesGoodsOrServicesHimself,
    fact merchantSource "Der Unternehmer selbst gewährt hierfür den Zahlungsaufschub"
      m.suppliesThisAndDirectlyGrantsTheDeferral,
    fact merchantSource "Ein Dritter räumt das Darlehen, den Aufschub oder die sonstige Finanzierungshilfe nicht ein"
      m.noThirdPersonGrantsTheFinancing,
    fact merchantSource "Bei Zahlungsverzug können rechtlich lediglich begrenzte Kosten entstehen"
      m.legallyOnlyLimitedDefaultCostsArePossible,
    (match m.paymentAfterSupply with
     | some w => w.atMost 50 merchantSource
     | none => fact merchantSource "Vollständige Zahlungsfrist ab Lieferung oder Leistung bleibt offen" .unknown)])

def MerchantDeferral.specialConditions (m : MerchantDeferral) : Guard := .all [
  (match m.paymentAfterSupply with
   | some w => w.atMost 14 largeMerchantSource
   | none => fact largeMerchantSource "Gesamter Zahlungsaufschub ab Lieferung oder Leistung bleibt offen" .unknown),
  fact largeMerchantSource "Kein Dritter erwirbt genau die beurteilte Finanzierungshilfe"
    m.noThirdPersonAcquiresThisFinancing]

inductive SupplyObject where
  | specifiedThing (identity : String) | specifiedOtherService (identity : String)
  | notASingleSpecifiedSupply | unknown | disputed
  deriving Repr

def SupplyObject.identity : SupplyObject → Option String
  | .specifiedThing id | .specifiedOtherService id => some id
  | _ => none

structure Instalments where
  reference : LoanRef
  supply : SupplyObject
  contractPromisesThisSupply : Evidence := .unknown
  considerationPayableInInstalments : Evidence := .unknown
  otherExclusionsForCourtDocumentConsidered : Evidence := .unknown
  deriving Repr

def Instalments.scope (d : Instalments) (c : LoanContext) : Guard :=
  c.sameLoan d.reference instalmentSource "Teilzahlungsgeschäft" (.all [
    (match d.supply with
      | .specifiedThing id => .check "Der Gegenstand der konkreten Lieferung ist bestimmt" !id.isEmpty
      | .specifiedOtherService id => .check "Der Gegenstand der konkreten Dienstleistung ist bestimmt" !id.isEmpty
      | .notASingleSpecifiedSupply => .bottom
      | .unknown => fact instalmentSource "Bestimmte Sache oder bestimmte andere Leistung offen" .unknown
      | .disputed => fact instalmentSource "Bestimmte Sache oder bestimmte andere Leistung streitig" .disputed),
    fact instalmentSource "Der Unternehmer hat gerade diese Lieferung oder Leistung vertraglich versprochen"
      d.contractPromisesThisSupply,
    fact instalmentSource "Der Verbraucher hat dafür vereinbarte Teilzahlungen zu erbringen"
      d.considerationPayableInInstalments])

structure Facts where
  context : LoanContext
  kind : Kind
  chargedForAid : Evidence := .unknown
  use : Assessment UseAgreement := .unknown
  security : Assessment ConsumerLoanScope.Security := .unknown
  landPurpose : Assessment ConsumerLoanScope.LandPurpose := .unknown
  grantedFreeDeferralOnlyOnQualifyingSecurity : Evidence := .unknown
  priorClaim : Assessment PriorClaim := .unknown
  debitCard : Assessment DebitCard := .unknown
  merchant : Assessment MerchantDeferral := .unknown
  instalments : Assessment Instalments := .unknown
  pledge : Assessment ConsumerLoanScope.DeliveredPledge := .unknown
  employer : Assessment ConsumerLoanScope.EmployerLoan := .unknown
  publicInterest : Assessment ConsumerLoanScope.PublicLoan := .unknown
  court : Assessment ConsumerLoanScope.CourtFile := .unknown
  deriving Repr

def Facts.subject (f : Facts) : String :=
  s!"Finanzierungshilfe {f.context.reference.loan}, {f.context.reference.lender} und {f.context.reference.borrower}"

def Facts.basis (f : Facts) : Guard := .all [
  f.context.modernDate, f.context.roles,
  .check "Die Finanzierungshilfe und zwei verschiedene Vertragsparteien sind bezeichnet"
    (!f.context.reference.loan.isEmpty && !f.context.reference.lender.isEmpty &&
      !f.context.reference.borrower.isEmpty && f.context.reference.lender != f.context.reference.borrower)]

def Facts.deferral (f : Facts) : Guard :=
  fact generalSource "Der Unternehmer gewährt dem Verbraucher einen rechtlich beurteilten Zahlungsaufschub"
    (match f.kind with
    | .deferral qualified => qualified
    | .otherAid _ | .objectUse | .unrelated => .no | .unknown => .unknown | .disputed => .disputed)

def Facts.useClause (f : Facts) (which : UseClause) : Guard :=
  f.use.guard which.source "Gegenstandsbezogener Nutzungsvertrag und konkret vereinbarte Klausel"
    (·.clause f.context which)

def Facts.deemedUse (f : Facts) : Guard :=
  .any ([.consumerMustAcquire, .consumerMayAcquire, .traderMayDemand, .terminalValue].map f.useClause)

def Facts.qualifies (f : Facts) : Guard :=
  match f.kind with
  | .deferral _ => f.deferral
  | .otherAid e => fact generalSource "Der Unternehmer gewährt dem Verbraucher sonst eine rechtlich bezeichnete Finanzierungshilfe" e
  | .objectUse => f.deemedUse
  | .unrelated => .bottom
  | .unknown => fact generalSource "Art der konkret gewährten Finanzierung bleibt offen" .unknown
  | .disputed => fact generalSource "Art der konkret gewährten Finanzierung ist streitig" .disputed

def Facts.secured (f : Facts) : Guard :=
  f.security.guard securitySource "Beurteilte Grundpfand- oder Reallastbesicherung"
    (·.guard f.context)

def Facts.forLand (f : Facts) : Guard :=
  f.landPurpose.guard landPurposeSource "Erwerbs- oder Erhaltungszweck bei Grundstück, Gebäude oder grundstücksgleichem Recht"
    (·.guard f.context)

def Facts.paid (f : Facts) : Guard :=
  fact landSource "Die Finanzierungshilfe wird tatsächlich gegen ein rechtlich festgestelltes Entgelt gewährt" f.chargedForAid

def Facts.freePriorDeferral (f : Facts) : Guard := .all [
  f.deferral, .deny f.paid,
  f.priorClaim.guard priorDebtSource "Stundung einer schon bestehenden Forderung" (·.scope f.context)]

def Facts.debitException (f : Facts) : Guard :=
  f.debitCard.guard debitSource "Konkrete Debitkarte mit Zahlungsaufschub" (·.scope f.context)

def Facts.merchantException (f : Facts) : Guard :=
  f.merchant.guard merchantSource "Lieferantenaufschub" (fun m => .all [
    f.deferral, .deny f.paid, m.qualified f.context,
    .any [.deny (m.largeDistance f.context), m.specialConditions]])

def Facts.deemedPaidDeferral (f : Facts) : Guard := .all [
  f.deferral, .deny f.paid,
  fact deemedPaidSource "Der unentgeltliche Zahlungsaufschub hängt von der Besicherung genau dieser Forderung durch Grundpfandrecht oder Reallast ab"
    f.grantedFreeDeferralOnlyOnQualifyingSecurity]

inductive Family where
  | ordinary | landRelated
  deriving BEq, Repr

def Facts.baseFamily (f : Facts) : Family → Guard
  | .ordinary => .all [f.basis, f.qualifies,
      .deny (.any [f.secured, f.forLand, f.freePriorDeferral, f.debitException, f.merchantException])]
  | .landRelated => .all [f.basis, f.qualifies, .any [f.paid, f.deemedPaidDeferral], .any [f.secured, f.forLand]]

def Facts.hardExclusion (f : Facts) : Guard := .any [
  f.pledge.guard generalExclusionSource "Haftung allein aus tatsächlich übergebener Pfandsache nach § 491 Abs. 2 S. 2 Nr. 1"
    (·.guard f.context),
  f.employer.guard generalExclusionSource "Begünstigung nach § 491 Abs. 2 S. 2 Nr. 2 und Abs. 3 S. 2"
    (·.guard f.context),
  f.publicInterest.guard generalExclusionSource "Einschlägiger Förderfall nach § 491 Abs. 2 S. 2 Nr. 3"
    (·.guard f.context)]

def Facts.judicial (f : Facts) : Guard :=
  f.court.guard generalExclusionSource "Gerichtliches Protokoll oder Vergleichsbeschluss mit den konkreten Pflichtangaben nach § 491 Abs. 4"
    (·.guard f.context)

def Facts.instalment (f : Facts) : Guard :=
  f.instalments.guard instalmentSource "Bestimmte Lieferung oder Leistung gegen Teilzahlungen" (·.scope f.context)

def Facts.particularFinancing (f : Facts) : Guard :=
  .all [.any [f.baseFamily .ordinary, f.baseFamily .landRelated], f.instalment, .deny f.hardExclusion]

def Facts.instalmentFor (f : Facts) (object : String) : Guard := .all [
  f.particularFinancing,
  f.instalments.guard instalmentSource "Der Vertrag betrifft genau die geprüfte Lieferung oder Leistung" (fun i =>
    if i.supply.identity == some object then i.scope f.context
    else fact instalmentSource "Zuordnung der Wirkung zur konkret vereinbarten Sache oder Leistung bleibt offen" .unknown)]

inductive Target where
  | linked358 (part : ConsumerLoanScope.LinkedPart) | linked359 | related360
  | information491a (part : ConsumerLoanScope.InformationPart)
  | form492 (part : ConsumerLoanScope.FormPart)
  | tying492a | tyingExceptions492b | subsequent493
  | defects494FirstThree | defects494SixSecondHalf | defects494Other
  | withdrawal495 | defenses496 | default497 | forbearance497a | defaultTermination498 | lenderTermination499
  | borrowerTermination500 | prepayment500 | costReduction501 | otherCosts501 | compensation502 | foreignCurrency503
  | creditReview505aToE | advice511 | instalmentForm507 | instalmentRescission508
  deriving BEq, Repr

def Target.label : Target → String
  | .linked358 p => (ConsumerLoanScope.Provision.linked358 p).label | .linked359 => "§ 359" | .related360 => "§ 360"
  | .information491a p => (ConsumerLoanScope.Provision.info p).label
  | .form492 p => (ConsumerLoanScope.Provision.form p).label
  | .tying492a => "§ 492a" | .tyingExceptions492b => "§ 492b" | .subsequent493 => "§ 493"
  | .defects494FirstThree => "§ 494 Abs. 1 bis 3" | .defects494SixSecondHalf => "§ 494 Abs. 6 S. 2 Hs. 2"
  | .defects494Other => "§ 494, übrige Teile" | .withdrawal495 => "§ 495" | .defenses496 => "§ 496"
  | .default497 => "§ 497" | .forbearance497a => "§ 497a" | .defaultTermination498 => "§ 498"
  | .lenderTermination499 => "§ 499" | .borrowerTermination500 => "§ 500 Abs. 1"
  | .prepayment500 => "§ 500 Abs. 2" | .costReduction501 => "§ 501 Abs. 1" | .otherCosts501 => "§ 501 Abs. 2"
  | .compensation502 => "§ 502" | .foreignCurrency503 => "§ 503" | .creditReview505aToE => "§§ 505a bis 505e"
  | .advice511 => "§ 511" | .instalmentForm507 => "§ 507" | .instalmentRescission508 => "§ 508"

def Target.requiresInstalments : Target → Bool
  | .instalmentForm507 | .instalmentRescission508 => true | _ => false

def Target.excludedForTerminalValue : Target → Bool
  | .prepayment500 | .costReduction501 | .compensation502 => true | _ => false

def Target.excludedByContractFormSubstitution : Target → Bool
  | .defects494FirstThree | .defects494SixSecondHalf => true | _ => false

def Target.judicialClause : Target → Bool
  | .linked358 .two | .linked358 .four | .information491a _ | .form492 _ | .tying492a | .tyingExceptions492b
  | .subsequent493 | .defects494FirstThree | .defects494SixSecondHalf | .defects494Other | .withdrawal495
  | .forbearance497a | .creditReview505aToE | .advice511 => true
  | _ => false

def Target.listed (p : Target) (family : Family) : Bool :=
  match p with
  | .form492 .power => false
  | .foreignCurrency503 => family == .landRelated
  | _ => true

def Facts.judicialAllows (f : Facts) (p : Target) : Guard :=
  if p.judicialClause then .deny f.judicial
  else if p == .instalmentForm507 then
    .any [.deny f.judicial, .all [f.judicial,
      f.instalments.guard generalExclusionSource "Gesonderte rechtliche Einordnung der §-507-Sonderfolge beim Gerichtsfall" (fun i =>
        fact generalExclusionSource "Die konkret geprüfte Rechtsfolge nach § 507 bleibt trotz des gerichtlichen Vertrags anwendbar"
          i.otherExclusionsForCourtDocumentConsidered)]]
  else .top

def Facts.boundFor (f : Facts) (family : Family) (p : Target) : Guard := .all [
  f.baseFamily family, .deny f.hardExclusion,
  .check "Die konkret bezeichnete Regel liegt in der entsprechenden gesetzlichen Reichweite" (p.listed family),
  f.judicialAllows p,
  (if p.requiresInstalments then f.instalment else .top),
  (if p.excludedByContractFormSubstitution then .deny f.instalment else .top),
  (if p.excludedForTerminalValue then .deny (f.useClause .terminalValue) else .top)]

def Facts.ruleFor (f : Facts) (p : Target) : Guard :=
  .any [f.boundFor .ordinary p, f.boundFor .landRelated p]

structure Money where
  cent : Nat
  currency : String
  valueLegallyEstablished : Evidence := .unknown
  deriving Repr

def Money.guard (m : Money) (src : String) : Guard := .all [
  .check "Währung des genau bezeichneten Betrags ist aufgenommen" !m.currency.isEmpty,
  fact src "Der bezifferte Betrag entspricht dem rechtlich festgestellten Preis in dieser Währung" m.valueLegallyEstablished]

/-- Der Anschaffungspreis geht nur vor, wenn der Unternehmer den bestimmten
    Gegenstand tatsächlich für den Verbraucher erworben hat. -/
inductive PriceEvidence where
  | cashPrice (value : Money) (noAcquisitionForTheConsumer : Evidence)
  | acquiredPrice (value : Money) (acquiredForTheConsumer : Evidence)
  | unknown | disputed
  deriving Repr

inductive AmountBasis where
  | netLoan (value : Money)
  | substitute (knownNoNetAmountByContractType : Evidence) (prices : PriceEvidence)
  | unknown | disputed
  deriving Repr

structure AmountFile where
  reference : LoanRef
  basis : AmountBasis
  deriving Repr

def AmountFile.substitute (q : AmountFile) (f : Facts) : Guard :=
  f.context.sameLoan q.reference amountSource "Betrags- und Preisakte" (.all [
    .any [f.baseFamily .ordinary, f.baseFamily .landRelated], .deny f.hardExclusion,
    match q.basis with
    | .netLoan _ => .bottom
    | .substitute missing prices => .all [
        fact amountSource "Nach dieser Vertragsart ist nachweislich kein Nettodarlehensbetrag vorhanden" missing,
        match prices with
        | .cashPrice m noAcquisition => .all [
            fact amountSource "Der Unternehmer hat den Gegenstand nicht für den Verbraucher erworben" noAcquisition,
            m.guard amountSource]
        | .acquiredPrice m actualAcquisition => .all [
            fact amountSource "Der Unternehmer hat gerade diesen Gegenstand für den Verbraucher erworben" actualAcquisition,
            m.guard amountSource]
        | .unknown => fact amountSource "Gesetzlich einschlägige Preisgrundlage ist offen" .unknown
        | .disputed => fact amountSource "Gesetzlich einschlägige Preisgrundlage ist streitig" .disputed]
    | .unknown => fact amountSource "Ob dieser Vertragsart ein Nettodarlehensbetrag fehlt, ist offen" .unknown
    | .disputed => fact amountSource "Vorhandensein eines Nettodarlehensbetrags ist streitig" .disputed])

def AmountFile.principal (q : AmountFile) (f : Facts) : Option Money :=
  match q.basis with
  | .substitute _ (.cashPrice m _) | .substitute _ (.acquiredPrice m _) =>
    if (q.substitute f).established then some m else none
  | _ => none

private def branch (id text : String) (sources : List String) (f : Facts) (g : Guard) : Branch String :=
  ⟨"financing-aid-" ++ id, sources, f.subject, text, g, if g.established then f.context.timeMark else none⟩

def classifiedRule (f : Facts) (family : Family) : Branch String :=
  match family with
  | .ordinary => branch "ordinary"
      "Die konkret zustande gekommene oder beabsichtigte Gestaltung fällt in die Kategorie des Absatzes 1."
      [generalSource] f (f.baseFamily family)
  | .landRelated => branch "land-related"
      "Die konkret zustande gekommene oder beabsichtigte Finanzierung fällt in die Kategorie des Absatzes 1a."
      [landSource] f (f.baseFamily family)

def securityRoute (f : Facts) : Branch String :=
  branch "security" "Die bezeichnete Sicherheit schließt Absatz 1 aus. Absatz 1a ist gesondert zu prüfen."
    [securitySource] f (.all [f.basis, f.qualifies, f.secured])

def landPurposeRoute (f : Facts) : Branch String :=
  branch "land-purpose" "Der zugrunde liegende Immobilienzweck schließt Absatz 1 aus. Absatz 1a ist gesondert zu prüfen."
    [landPurposeSource] f (.all [f.basis, f.qualifies, f.forLand])

def priorClaimRule (f : Facts) : Branch String :=
  branch "prior-claim" "Die unentgeltliche Stundung der konkret schon bestehenden Forderung ist von Absatz 1 ausgenommen."
    [priorDebtSource] f (.all [f.basis, f.freePriorDeferral])

def debitCardRule (f : Facts) : Branch String :=
  branch "deferred-debit-card" "Der konkret beurteilte Debitkartenvertrag ist von Absatz 1 ausgenommen."
    [debitSource] f (.all [f.basis, f.qualifies, f.debitException])

def merchantRule (f : Facts) : Branch String :=
  branch "merchant-deferral" "Der Zahlungsaufschub des Lieferanten erfüllt die konkret anwendbaren Ausschlussbedingungen."
    [merchantSource] f (.all [f.basis, f.merchantException])

def largeMerchantRule (f : Facts) : Branch String :=
  branch "restricted-merchant-deferral"
    "Der Aufschub beim belegten großen Fernabsatzanbieter erfüllt auch die 14-Tage-Bedingung und den Ausschluss des Dritterwerbs."
    [largeMerchantSource, merchantSource] f (.all [f.basis, f.deferral, .deny f.paid,
      f.merchant.guard largeMerchantSource "Lieferantenaufschub bei der konkret betroffenen Informationsdienstleistung"
        (fun m => .all [m.qualified f.context, m.largeDistance f.context, m.specialConditions])])

def deemedPaidRule (f : Facts) : Branch String :=
  branch "deemed-paid" "Der unentgeltliche Zahlungsaufschub gilt wegen der konkret vereinbarten Sicherheitsvoraussetzung als entgeltlich."
    [deemedPaidSource] f (.all [f.basis, f.deemedPaidDeferral])

def objectUseRule (f : Facts) : Branch String :=
  branch "qualified-object-use"
    "Der Gegenstandsnutzungsvertrag erfüllt eine gesetzliche Alternative der Einordnung als Finanzierungshilfe."
    [useSource] f (.all [f.basis, f.deemedUse])

def useClauseRule (f : Facts) (kind : UseClause) : Branch String :=
  branch ("use-clause-" ++ kind.source) kind.label [useSource, kind.source] f (.all [f.basis, f.useClause kind])

def generalExclusionRule (f : Facts) (p : Target) : Branch String :=
  branch ("target-excluded-by-491-" ++ p.label)
    s!"Die konkrete Ausschlussbestimmung aus § 491 sperrt {p.label} für die belegte Finanzierungshilfe."
    [generalExclusionSource] f (.all [.any [f.baseFamily .ordinary, f.baseFamily .landRelated],
      .any [f.hardExclusion, if p.judicialClause then f.judicial else .bottom]])

def terminalValueExclusionRule (f : Facts) (p : Target) : Branch String :=
  branch ("target-excluded-due-to-terminal-value-" ++ p.label)
    s!"{p.label} ist wegen der belegten Endwertpflicht aus der konkreten Gegenstandsnutzung ausgeschlossen."
    [useExclusionSource, useValueSource] f (.all [f.basis, f.useClause .terminalValue,
      .check "Genau dieser Zielzweig steht im Ausschlusskatalog des § 506 Abs. 2 Satz 2" p.excludedForTerminalValue])

def additionalInstalmentRule (f : Facts) : Branch String :=
  branch "instalment-qualification" "Die konkret vereinbarte bestimmte Lieferung oder Leistung gegen Teilzahlungen eröffnet die Sonderprüfung nach §§ 507 und 508."
    [instalmentSource] f f.particularFinancing

def extensionRule (f : Facts) (family : Family) (p : Target) : Branch String :=
  branch ("target-" ++ toString (family == .landRelated) ++ "-" ++ p.label)
    s!"Der Verweis eröffnet für die konkret beurteilte Finanzierung die entsprechende Prüfung nach {p.label}. Deren eigene Voraussetzungen bleiben gesondert zu prüfen."
    [if family == .ordinary then generalSource else landSource] f (f.boundFor family p)

def amountRule (f : Facts) (q : AmountFile) : Branch String :=
  branch "substitute-net-amount" (match q.principal f with
    | some value => s!"Anstelle des nicht vorgesehenen Nettodarlehensbetrags gilt der konkret bestimmte Preis von {value.cent} Hundertsteln in {value.currency}."
    | none => "Der gesetzlich einschlägige Barzahlungs- oder Anschaffungspreis tritt an die Stelle des Nettodarlehensbetrags.")
    [amountSource] f (q.substitute f)

namespace Examples

def t (d : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2026 12 d, 0⟩
def ref : LoanRef := ⟨"Finanzierungshilfe F-506", "Händler H", "Vera V"⟩
def context : LoanContext := ⟨ref, t 3, t 20, .concluded, .given .yes, .given .yes, .no, .yes, .yes⟩
def pair : Instalments := ⟨ref, .specifiedThing "Regal R", .yes, .yes, .unknown⟩
def ordinary : Facts := {
  context := context, kind := .deferral .yes, chargedForAid := .yes,
  use := .absent .yes, security := .absent .yes, landPurpose := .absent .yes,
  priorClaim := .absent .yes, debitCard := .absent .yes, merchant := .absent .yes,
  instalments := .recorded pair, pledge := .absent .yes, employer := .absent .yes,
  publicInterest := .absent .yes, court := .absent .yes }
private def landSecurity : ConsumerLoanScope.Security := ⟨ref, "Grundbuch R", .groundLien, .yes⟩
private def landPurpose : ConsumerLoanScope.LandPurpose := ⟨ref, "Haus H", .existingBuildingOwnership, .preserve, .yes⟩
private def landByPurpose : Facts := { ordinary with landPurpose := .recorded landPurpose }
private def landBySecurity : Facts := { ordinary with security := .recorded landSecurity }
private def landByDeeming : Facts :=
  { landBySecurity with chargedForAid := .no, grantedFreeDeferralOnlyOnQualifyingSecurity := .yes }
private def prior : PriorClaim := ⟨ref, "Alte Forderung A", .occurred (t 1), .yes, .unknown⟩
private def free : Facts := { ordinary with chargedForAid := .no }
private def debit : DebitCard := ⟨ref, "Karte K", .yes, .yes, some ⟨40, .yes⟩, .yes, .yes⟩
private def merchant : MerchantDeferral := {
  reference := ref, underlyingSupply := "Liefervertrag L", suppliesGoodsOrServicesHimself := .yes,
  noThirdPersonGrantsTheFinancing := .yes, suppliesThisAndDirectlyGrantsTheDeferral := .yes,
  paymentAfterSupply := some ⟨50, .yes⟩, legallyOnlyLimitedDefaultCostsArePossible := .yes,
  online := { qualifiesAsMicroSmallOrMediumUnderRecommendation := .yes }, noThirdPersonAcquiresThisFinancing := .yes }
private def distanceDetails : ConsumerContractScope.Facts :=
  let closing := (t 3).tick?.getD 0
  let close : ConsumerContractScope.Communication := ⟨⟨"Bestellportal", closing, .yes⟩, .business, .digitalServiceDDG, .yes⟩
  { asOf := (t 20).tick?.getD 0
    contract := ⟨merchant.underlyingSupply, ref.borrower, ref.lender, closing, .yes, .yes, .given .yes, .given .yes, .yes⟩
    sales := { distanceAtConclusion := ⟨some close, .no⟩, negotiationsExhaustive := .yes, organisedDistanceSalesOrService := .yes } }
private def large : MerchantDeferral :=
  { merchant with
    online := ⟨.no, .yes, .recorded ⟨distanceDetails, .yes⟩⟩
    paymentAfterSupply := some ⟨14, .yes⟩ }
private def longer (facts : ConsumerContractScope.Facts) : Facts := { free with merchant := .recorded { large with
  online := { large.online with serviceDistance := .recorded ⟨facts, .yes⟩ }
  paymentAfterSupply := some ⟨15, .yes⟩ } }
private def tooLateRecord : ConsumerContractScope.Facts :=
  { distanceDetails with asOf := (t 22).tick?.getD 0 }
private def claimedFutureSale : ConsumerContractScope.Facts := { distanceDetails with
  contract := { distanceDetails.contract with atTime := (t 22).tick?.getD 0 } }
private def priorDateOpen : Facts := { free with
  context := { context with relevantTimeEstablished := .unknown }
  priorClaim := .recorded { prior with arose := .occurred (t 8) } }
private def use : UseAgreement := ⟨ref, "Fahrzeug N", .yes, .no, .yes, .no, .no⟩
private def usage : Facts := { ordinary with kind := .objectUse, use := .recorded use, instalments := .absent .yes }
private def endValue : Facts := { usage with use := .recorded { use with consumerGuaranteesDeterminedTerminalValue := .yes } }
private def pledge : ConsumerLoanScope.DeliveredPledge := ⟨ref, "Vase V", .yes, .yes, .yes⟩
private def courtFile : ConsumerLoanScope.CourtFile :=
  ⟨ref, "Gerichtsprotokoll G", .occurred (t 6), .recordedProtocol .yes .yes, .yes, .yes, .yes⟩
private def judicial : Facts := { ordinary with court := .recorded courtFile }
private def cash : AmountFile := ⟨ref, .substitute .yes (.cashPrice ⟨88000, "EUR", .yes⟩ .yes)⟩
private def cost : AmountFile := ⟨ref, .substitute .yes (.acquiredPrice ⟨84000, "EUR", .yes⟩ .yes)⟩
private def early : Facts := { ordinary with context := { context with atTime := ⟨date("2026-11-19"), 0⟩ } }
private def opens (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 6800000

theorem landPurposeSecurityAndPriceOfAidHaveDistinctRoles :
    (ordinary.baseFamily .ordinary).established = true ∧
    (ordinary.baseFamily .landRelated).established false = true ∧
    (landByPurpose.baseFamily .ordinary).established false = true ∧
    (landByPurpose.baseFamily .landRelated).established = true ∧
    (landBySecurity.baseFamily .landRelated).established = true ∧
    (landByDeeming.baseFamily .landRelated).established = true ∧
    (({ landByPurpose with chargedForAid := .no, grantedFreeDeferralOnlyOnQualifyingSecurity := .no } : Facts).baseFamily
      .landRelated).established false = true := by decide

theorem statutoryDeferralExceptionsObservePaymentAndAcquisitionLimits :
    ({ free with priorClaim := .recorded prior } : Facts).freePriorDeferral.established = true ∧
    ({ ordinary with priorClaim := .recorded prior } : Facts).freePriorDeferral.established false = true ∧
    ({ ordinary with debitCard := .recorded debit } : Facts).debitException.established = true ∧
    ({ ordinary with debitCard := .recorded { debit with repaymentAfterFunds := some ⟨41, .yes⟩ } } : Facts).debitException.established false = true ∧
    ({ free with merchant := .recorded merchant } : Facts).merchantException.established = true ∧
    ({ free with merchant := .recorded large } : Facts).merchantException.established = true ∧
    ({ free with merchant := .recorded { large with paymentAfterSupply := some ⟨15, .yes⟩ } } : Facts).merchantException.established false = true ∧
    ({ free with merchant := .recorded { large with noThirdPersonAcquiresThisFinancing := .no } } : Facts).merchantException.established false = true ∧
    opens (longer tooLateRecord).merchantException = true ∧
    opens (longer claimedFutureSale).merchantException = true ∧
    opens priorDateOpen.freePriorDeferral = true ∧
    opens ({ free with merchant := .recorded { large with noThirdPersonAcquiresThisFinancing := .unknown } } : Facts).merchantException = true := by decide

theorem financingExtensionsRespectTheirOwnObjectAndStatutoryLimits :
    (usage.useClause .consumerMayAcquire).established = true ∧
    (usage.useClause .consumerMustAcquire).established false = true ∧
    (usage.boundFor .ordinary .prepayment500).established = true ∧
    (endValue.boundFor .ordinary .prepayment500).established false = true ∧
    (endValue.boundFor .ordinary .borrowerTermination500).established = true ∧
    (endValue.boundFor .ordinary .costReduction501).established false = true ∧
    (endValue.boundFor .ordinary .otherCosts501).established = true ∧
    (ordinary.boundFor .ordinary (.form492 .power)).established false = true ∧
    (ordinary.boundFor .ordinary .foreignCurrency503).established false = true ∧
    (landByPurpose.boundFor .landRelated .foreignCurrency503).established = true ∧
    (ordinary.instalmentFor "Regal R").established = true ∧
    opens (ordinary.instalmentFor "Anderer Gegenstand") = true ∧
    (ordinary.boundFor .ordinary .defects494FirstThree).established false = true ∧
    (ordinary.boundFor .ordinary .defects494Other).established = true ∧
    (({ ordinary with pledge := .recorded pledge } : Facts).boundFor .ordinary .defaultTermination498).established false = true ∧
    (judicial.boundFor .ordinary (.linked358 .two)).established false = true ∧
    (judicial.boundFor .ordinary .related360).established = true ∧
    opens (judicial.boundFor .ordinary .instalmentForm507) = true ∧
    (early.baseFamily .ordinary).established false = true := by decide

theorem amountSubstitutionsKeepNetAmountAndPriceGroundSeparate :
    ((cash.principal ordinary).map (·.cent)) = some 88000 ∧
    ((cost.principal ordinary).map (·.cent)) = some 84000 ∧
    (({ cost with basis := .netLoan ⟨71000, "EUR", .yes⟩ } : AmountFile).principal ordinary).isNone = true ∧
    opens (({ cash with basis := .unknown } : AmountFile).substitute ordinary) = true := by decide

private def demo (id desc : String) (f : Facts) (results : List (Branch String))
    (limits : List String := []) : PackageCase := {
  id := "FH-" ++ id, description := desc, asOf := f.context.evaluationMark,
  issues := "Einordnung oder genau bezeichnete entsprechende Anwendung nach § 506 BGB." :: limits
  premises := [⟨s!"{f.subject}. Erfasste Gestaltung {f.context.atTime.display}. Bewertungszeit {f.context.asOf.display}.",
    .yes, .casePremise, []⟩]
  findings := results.zipIdx.map fun (result, i) => { result with id := result.id ++ "-" ++ toString (i + 1) } }

def package : Package := {
  id := "consumer-financing-aid-scope",
  title := "§ 506 BGB: Zahlungsaufschub und sonstige Finanzierungshilfen",
  cases := [
    demo "NORMAL-UND-TEILZAHLUNG" "Entgeltlicher Aufschub für ein bestimmtes Regal in Teilzahlungen. Keine Ausnahme ist einschlägig."
      ordinary [classifiedRule ordinary .ordinary, additionalInstalmentRule ordinary,
        extensionRule ordinary .ordinary (.form492 .primary), extensionRule ordinary .ordinary (.form492 .power),
        extensionRule ordinary .ordinary .instalmentForm507, extensionRule ordinary .ordinary .instalmentRescission508],
    demo "IMMOBILIENZWECK" "Entgeltliche Hilfe zur Erhaltung des Eigentums an einem bestehenden Gebäude."
      landByPurpose [landPurposeRoute landByPurpose, classifiedRule landByPurpose .ordinary, classifiedRule landByPurpose .landRelated,
        extensionRule landByPurpose .landRelated .foreignCurrency503],
    demo "GRUNDPFAND-ALS-BESICHERUNG" "Entgeltlicher Aufschub mit rechtlich verifiziertem Grundpfandrecht."
      landBySecurity [securityRoute landBySecurity, classifiedRule landBySecurity .landRelated],
    demo "SICHERHEIT-ALS-BEDINGUNG" "Unentgeltlicher Aufschub, aber ausweislich der Vereinbarung von der konkreten Grundpfandsicherheit abhängig."
      landByDeeming [deemedPaidRule landByDeeming, classifiedRule landByDeeming .landRelated],
    let unpaidLand := { landByPurpose with chargedForAid := .no, grantedFreeDeferralOnlyOnQualifyingSecurity := .no }
    demo "UNENTGELTLICH-OHNE-SICHERHEITSBEDINGUNG" "Immobilienzweck bei unentgeltlicher Finanzierung ohne Sicherheitenbedingung."
      unpaidLand [deemedPaidRule unpaidLand, classifiedRule unpaidLand .landRelated],
    demo "ALTE-FORDERUNG" "Stundung für eine schon entstandene, genau bezeichnete Forderung."
      free [priorClaimRule { free with priorClaim := .recorded prior }, priorClaimRule { ordinary with priorClaim := .recorded prior }],
    demo "ALTE-FORDERUNG-STUNDUNGSZEIT-OFFEN" "Die Entstehung der Forderung steht fest. Für die Stundung ist nur ein ungesicherter Datumseintrag vorhanden."
      priorDateOpen [priorClaimRule priorDateOpen],
    demo "DEBITKARTE-40-ODER-41" "Zwei Varianten mit zinsfreier Debitkarte, rechtlich geringen Entgelten und unterschiedlicher Frist."
      ordinary [debitCardRule { ordinary with debitCard := .recorded debit },
        debitCardRule { ordinary with debitCard := .recorded { debit with repaymentAfterFunds := some ⟨41, .yes⟩ } }],
    demo "LIEFERANT-50-TAGE" "Ein kleines Unternehmen räumt 50 Tage ein. Kein Dritter finanziert und möglicher Verzug kostet nur begrenzt."
      free [merchantRule { free with merchant := .recorded merchant }],
    demo "LIEFERANT-51-TAGE" "Alle anderen Voraussetzungen sind belegt, die Zahlungsfrist beträgt 51 Tage."
      free [merchantRule { free with merchant := .recorded { merchant with paymentAfterSupply := some ⟨51, .yes⟩ } }],
    demo "FERNABSATZ-14-TAGE-OHNE-DRITTERWERB" "Großer Dienst der Informationsgesellschaft im Fernabsatz. Zahlungsfrist 14 Tage und kein Dritterwerb."
      free [largeMerchantRule { free with merchant := .recorded large }, merchantRule { free with merchant := .recorded large }],
    demo "FERNABSATZ-15-TAGE" "Großer Dienst der Informationsgesellschaft im Fernabsatz. Die Frist von 15 Tagen überschreitet den besonderen Grenzwert."
      free [merchantRule { free with merchant := .recorded { large with paymentAfterSupply := some ⟨15, .yes⟩ } }],
    demo "FERNABSATZ-DRITTER-ERWIRBT" "Der Unternehmer selbst gewährte den Zahlungsaufschub. Ein Dritter erwirbt die Forderung."
      free [merchantRule { free with merchant := .recorded { large with noThirdPersonAcquiresThisFinancing := .no } }],
    demo "FERNABSATZ-DRITTERWERB-OFFEN" "Gewährung durch einen Dritten ist ausgeschlossen. Ob ein Dritter den Aufschub erwirbt, bleibt offen."
      free [merchantRule { free with merchant := .recorded { large with noThirdPersonAcquiresThisFinancing := .unknown } }],
    demo "FERNABSATZ-AKTE-UEBERSCHREITET-HORIZONT" "Die vorgelegte Vertriebsakte geht über den historischen Bewertungszeitpunkt hinaus. Ob die gesetzliche Sondergrenze die 15 Tage ausschließt, bleibt offen."
      free [merchantRule (longer tooLateRecord)],
    demo "FERNABSATZ-ANGEBLICHER-ABSCHLUSS-IN-ZUKUNFT" "Die Vertriebsakte behauptet, dass ein erst nach ihrem eigenen Auswertungshorizont datierter Abschluss bereits vorliegt."
      free [merchantRule (longer claimedFutureSale)],
    demo "NUTZUNG-ERWERBSRECHT" "Die Verbraucherin darf das Fahrzeug erwerben. Eine Erwerbspflicht besteht nach der geprüften Vertragsakte nicht."
      usage [objectUseRule usage, useClauseRule usage .consumerMayAcquire, useClauseRule usage .consumerMustAcquire,
        classifiedRule usage .ordinary],
    demo "NUTZUNG-ERWERBSPFLICHT" "Im Vertrag über die Nutzung ist eine Erwerbspflicht vereinbart."
      usage [useClauseRule { usage with use := .recorded { use with consumerMustAcquire := .yes } } .consumerMustAcquire],
    demo "NUTZUNG-VERLANGENSDARF" "Der Unternehmer kann nach dem konkreten Vertrag den Erwerb durch die Verbraucherin verlangen."
      usage [useClauseRule { usage with use := .recorded { use with traderMayDemand := .yes } } .traderMayDemand],
    demo "NUTZUNG-BESTIMMTER-ENDWERT" "Die Verbraucherin haftet bei Vertragsende für den konkret bestimmten Wert."
      endValue [useClauseRule endValue .terminalValue, terminalValueExclusionRule endValue .prepayment500,
        terminalValueExclusionRule endValue .costReduction501, terminalValueExclusionRule endValue .compensation502,
        extensionRule endValue .ordinary .borrowerTermination500, extensionRule endValue .ordinary .otherCosts501],
    demo "NUTZUNG-BLOSSE-GEBRAUCHSUEBERLASSUNG" "Der Gegenstand wird genutzt, aber sämtliche gesetzlich bezeichneten Erwerbs- und Endwertklauseln sind ausdrücklich ausgeschlossen."
      usage [objectUseRule { usage with use := .recorded { use with consumerMayAcquire := .no } }],
    demo "PFAND-AUSSCHLUSS" "Die Haftung beschränkt sich auf die zum Pfand übergebene Vase."
      ordinary [generalExclusionRule { ordinary with pledge := .recorded pledge } .instalmentForm507,
        extensionRule { ordinary with pledge := .recorded pledge } .ordinary .instalmentForm507],
    demo "GERICHT-NUR-BESTIMMTE-ZWEIGE" "Ordnungsgemäßes Gerichtsprotokoll mit sämtlichen finanziellen Angaben im selben Geschäft."
      judicial [generalExclusionRule judicial (.linked358 .two), extensionRule judicial .ordinary .related360,
        extensionRule judicial .ordinary .instalmentForm507],
    demo "BARZAHLUNGSPREIS" "Die Vertragsart hat keinen Nettodarlehensbetrag. Der Unternehmer hat das Regal nicht für die Verbraucherin erworben."
      ordinary [amountRule ordinary cash],
    demo "ANSCHAFFUNGSPREIS" "Der Unternehmer erwarb den bestimmten Gegenstand für die Verbraucherin. Sein Preis ist mit 840 Euro belegt."
      ordinary [amountRule ordinary cost],
    demo "NETTOBETRAG-VORHANDEN" "Der konkrete Nettobetrag ist vorhanden. Die Ersatzbetragsbemessung ist gesperrt."
      ordinary [amountRule ordinary { cost with basis := .netLoan ⟨71000, "EUR", .yes⟩ }],
    demo "EFFEKTIVER-ABSCHLUSS-VOR-REFORM" "Die Finanzierungshilfe bestand bereits am 19. November 2026."
      early [classifiedRule early .ordinary]
      ["Die bisherige Fassung des § 506 wird gesondert beurteilt."]]
}

end Examples

def package : Package := Examples.package

end GermanLegalLean.BGB.ConsumerFinancingAidScope
