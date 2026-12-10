import GermanLegalLean.Statutes.BGB.NonFinancialWithdrawalCompensation
import GermanLegalLean.Statutes.BGB.ConsumerFinancingAidScope
import GermanLegalLean.Statutes.BGB.ConstructionWithdrawalClock

namespace GermanLegalLean.BGB.FinancialWithdrawalCompensation

open WithdrawalCompensationBasis
  (Identifiers PreciseCents Portion ActualPortion ConsumerMessage linkedEventDates highPriceConsistent)
open ConsumerLoanScope (Assessment)
open ConsumerWithdrawalBasics (Returner PerformanceReceipt)
open ConstructionWithdrawalClock (EndTreatment)
open AvoidanceGrounds (Moment)
open PerformanceBreach (Occurrence)
open Obligations (Datum)
open WorkContracts (fact gap)

abbrev returnSource := "bgb.357b.1.1.return-received-performance-within-thirty-days"
abbrev serviceSource := "bgb.357b.2.1.compensate-early-financial-service"
abbrev serviceWarningSource := "bgb.357b.2.1.1.consequence-advice-before-declaration"
abbrev serviceConsentSource := "bgb.357b.2.1.2.express-agreement-to-early-service"
abbrev limitedAidSource := "bgb.357b.2.2.corresponding-rules-for-aid-under-section-506-four"
abbrev digitalSource := "bgb.357b.2.3.compensate-nonphysical-digital-content"
abbrev digitalWarningSource := "bgb.357b.2.3.1.digital-compensation-advice-before-declaration"
abbrev digitalConsentSource := "bgb.357b.2.3.2.express-agreement-to-early-digital-delivery"
abbrev considerationSource := "bgb.357b.2.4.valuation-by-agreed-consideration"
abbrev marketSource := "bgb.357b.2.5.market-value-for-disproportionate-price"
abbrev interestSource := "bgb.357b.3.1.agreed-borrowing-rate-between-payment-and-repayment"
abbrev mortgageProofSource := "bgb.357b.3.2.proof-of-lower-mortgage-use-value"
abbrev mortgageLimitSource := "bgb.357b.3.3.only-the-lower-verified-amount"
abbrev remainingAidSource := "bgb.357b.3.4.corresponding-rules-for-aid-with-article-247-disclosures"
abbrev publicExpenseSource := "bgb.357b.3.5.only-nonrecoverable-expense-paid-to-public-body"

structure Case where
  context : WithdrawalCompensationBasis.Context
  financialKind : ConsumerContractScope.FinanceKind
  loan : Assessment ConsumerLoanScope.Facts := .unknown
  aid : Assessment ConsumerFinancingAidScope.Facts := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def Case.boundLoanContext (c : Case) (loan : ConsumerLoanScope.Context) (source : String) : Guard :=
  let key := c.context.ref
  let isSame := loan.reference.loan == key.contract && loan.reference.borrower == key.consumer &&
    loan.reference.lender == key.business && loan.timeMark == some c.context.withdrawal.contract.atTime &&
    loan.evaluationMark == some c.context.withdrawal.asOf
  .all [
    if isSame then .top else gap source "Kredit- oder Finanzierungshilfeakte ist genau diesem Vertrag, den Parteien und Zeitpunkten zugeordnet",
    loan.formed]

def Case.formedLoan (c : Case) (source : String) (test : ConsumerLoanScope.Facts → Guard) : Guard :=
  c.loan.guard source "Gesonderte Einordnung als Verbraucherdarlehensvertrag" fun loan =>
    .all [c.boundLoanContext loan.context source,test loan]

def Case.formedAid (c : Case) (source : String) (test : ConsumerFinancingAidScope.Facts → Guard) : Guard :=
  c.aid.guard source "Gesonderte Einordnung als gesetzlich bezeichnete Finanzierungshilfe" fun aid =>
    .all [c.boundLoanContext aid.context source,.any [aid.baseFamily .ordinary,aid.baseFamily .landRelated],test aid]

def Case.base (c : Case) (source : String) : Guard := .all [
  (c.context.exerciseOfRight source).1,
  fact source "Gepinnte Fassung von § 357b gilt für diese konkrete Rechtsfrage und Vertragsakte" c.pinnedLawApplies]

def Case.serviceRoute (c : Case) : Guard := .all [
  c.base serviceSource,c.financialKind.guard,
  .any [c.context.distribution.offPremises,c.context.distribution.distance]]

def Case.exceptedAid (c : Case) : Guard := .all [
  c.base limitedAidSource,c.formedAid limitedAidSource fun aid => .any [aid.hardExclusion,aid.judicial]]

def Case.otherAid (c : Case) : Guard := .all [
  c.base remainingAidSource,c.formedAid remainingAidSource fun aid => .deny (.any [aid.hardExclusion,aid.judicial])]

def Case.loanRoute (c : Case) (source : String) : Guard :=
  .all [c.base source,c.formedLoan source ConsumerLoanScope.Facts.anyConsumerLoan]

def Case.refundScope (c : Case) : Guard := .all [
  c.base returnSource,
  .any [c.financialKind.guard,c.formedLoan returnSource ConsumerLoanScope.Facts.anyConsumerLoan,
    c.formedAid returnSource (fun _ => .top)]]

structure ExternalReceipt where
  contract : Identifiers
  declaration : String
  access : Occurrence
  legallyEstablishedAtBusiness : Evidence := .unknown
  deriving Repr

structure ReturnClock where
  party : Returner
  starting : Moment
  endTreatment : EndTreatment
  externalReceipt : Option ExternalReceipt := none
  receivedByWithdrawalAtSharedTick : Evidence := .unknown
  deriving Repr

def ReturnClock.start (t : ReturnClock) (c : Case) : Guard × Option Tick :=
  let event := c.context.declarationEvent
  let (timing,relevant) := match t.party,c.context.exercise with
  | .consumer,_ => (.top,some event.atTime)
  | .business,.fromSection355 _ notice _ => notice.received c.context.withdrawal
  | .business,.externallyAssessed _ =>
    match t.externalReceipt with
    | none => (gap returnSource "Rechtlicher Zugang der konkreten Erklärung beim Unternehmer",none)
    | some doc =>
      let g := Guard.all [
        if doc.contract == c.context.ref && doc.declaration == event.name && !doc.access.name.isEmpty then .top
        else gap returnSource "Zugangsakte gehört genau zu dieser Widerrufserklärung und dem Unternehmer im widerrufenen Vertrag",
        doc.access.observed c.context.withdrawal.asOf "Zugang beim Unternehmer" [returnSource],
        c.context.coherentEvent doc.access returnSource,
        .check "Unternehmer hat die Erklärung frühestens bei ihrer Abgabe erhalten" (event.atTime ≤ doc.access.atTime),
        fact returnSource "Der rechtliche Zugang bei genau diesem Empfänger ist belegt" doc.legallyEstablishedAtBusiness]
      (g,if g.established then some doc.access.atTime else none)
  let verified := Guard.all [c.refundScope,timing]
  (verified,if verified.established then relevant else none)

def ReturnClock.limit (t : ReturnClock) (c : Case) (p : PerformanceReceipt) : Guard × Option Deadlines.Date :=
  let (effect,effectAt) := c.context.effectTime returnSource
  let (start,actual) := t.start c
  let anchor := Guard.all [effect,start,p.bound c.context.withdrawal t.party,
    c.context.coherentEvent p.arrival returnSource,
    match effectAt with
    | some atTime =>
      if p.arrival.atTime == atTime then
        fact returnSource "Bei gleicher Zeitmarke war die zurückzugewährende Leistung nachweislich beim Wirksamwerden des Widerrufs schon empfangen"
          t.receivedByWithdrawalAtSharedTick
      else .check "Die zurückzugewährende Leistung war beim rechtlich wirksamen Widerruf bereits empfangen"
        (p.arrival.atTime < atTime)
    | none => gap returnSource "Empfang der Leistung bis zum rechtlich wirksamen Widerruf",
    match actual,t.starting.tick? with
    | some a,some b =>
      if a == b then .top else fact returnSource "Rechtlicher Fristbeginn und zugeordneter Kalenderzeitpunkt sind widersprüchlich" .disputed
    | _,_ => gap returnSource "Kalenderzeitpunkt der Abgabe durch den Verbraucher oder des Zugangs beim Unternehmer"]
  match Deadlines.periodEnd t.starting.day .event (.days 30) with
  | .ok calendar =>
    let (treated,last) := t.endTreatment.last calendar returnSource
    let g := Guard.all [anchor,treated]
    (g,if g.established then last else none)
  | .error _ => (.all [anchor,gap returnSource "Kalendarische Bestimmung der Dreißigtagesfrist"],none)

inductive CorrespondingRule where
  | directReturnCosts | waivedDispatchAfterCollectionOffer | homeCollectionAtTraderExpense
  | compensationForGoods | compensationForServiceOrUtility | noCompensationForDigitalContent
  deriving Repr

def Case.correspondence (c : Case) (target : CorrespondingRule) : Guard := .all [c.exceptedAid,
  match target with
  | .directReturnCosts | .waivedDispatchAfterCollectionOffer | .homeCollectionAtTraderExpense
  | .compensationForGoods | .compensationForServiceOrUtility => .top
  | .noCompensationForDigitalContent => .bottom]

private def Case.corresponding357a (c : Case) : NonFinancialWithdrawalCompensation.Case :=
  ⟨c.context,.section357bParagraph2Sentence2 .yes⟩

def Case.correspondingGoodsOwed (c : Case) (loss : NonFinancialWithdrawalCompensation.GoodsLoss) : Guard :=
  .all [c.correspondence .compensationForGoods,loss.owed c.corresponding357a]

def Case.correspondingGoodsCompensation (c : Case) (loss : NonFinancialWithdrawalCompensation.GoodsLoss) :
    Guard × Option PreciseCents :=
  let (valuation,amount) := loss.amount c.corresponding357a
  let g := Guard.all [c.correspondence .compensationForGoods,valuation]
  (g,if g.established then amount else none)

def Case.correspondingServiceCompensation (c : Case) (supply : NonFinancialWithdrawalCompensation.RenderedService) : Guard :=
  .all [c.correspondence .compensationForServiceOrUtility,supply.owed c.corresponding357a]

structure Warning where
  contract : Identifiers
  subject : String
  document : String
  taught : Occurrence
  adviceSpecifiesThisCompensationConsequence : Evidence := .unknown
  actuallyInformedConsumer : Evidence := .unknown
  beforeDeclarationAtSharedTick : Evidence := .unknown
  deriving Repr

def Warning.beforeContractStatement (a : Warning) (c : Case) (object source : String) : Guard :=
  let declaration := c.context.withdrawal.originalDeclaration
  let ordered := if a.taught.name == declaration.name && a.taught.established == .yes && declaration.established == .yes then
      fact source "Die angeblich frühere Unterrichtung und die Vertragserklärung teilen dieselbe belegte Ereigniskennung" .disputed
    else if a.taught.atTime == declaration.atTime then
      fact source "Unterrichtung bei gleicher Zeitmarke nachweislich vor Abgabe der Vertragserklärung"
        a.beforeDeclarationAtSharedTick
    else .check "Unterrichtung lag vor der Abgabe der konkreten Vertragserklärung"
      (a.taught.atTime < declaration.atTime)
  .all [
    .check "Dokument, unterrichtete Person und Folge betreffen denselben Vertrag und Leistungsgegenstand"
      (a.contract == c.context.ref && a.subject == object && !object.isEmpty &&
        !a.document.isEmpty && !a.taught.name.isEmpty),
    a.taught.observed c.context.withdrawal.asOf "Erteilung der konkreten Wertersatzwarnung" [source],
    c.context.coherentEvent a.taught source,ordered,
    fact source "Der Verbraucher erhielt die konkrete Warnung tatsächlich" a.actuallyInformedConsumer,
    fact source "Der Hinweis benennt diese gesetzliche Wertersatzfolge" a.adviceSpecifiesThisCompensationConsequence]

inductive Product where
  | renderedFinancialService (identifiedService : Evidence)
  | digitalContentWithoutPhysicalMedium (classification : Evidence)
  deriving Repr

def Product.source : Product → String
  | .renderedFinancialService _ => serviceSource
  | .digitalContentWithoutPhysicalMedium _ => digitalSource

def Product.warningSource : Product → String
  | .renderedFinancialService _ => serviceWarningSource
  | .digitalContentWithoutPhysicalMedium _ => digitalWarningSource

def Product.consentSource : Product → String
  | .renderedFinancialService _ => serviceConsentSource
  | .digitalContentWithoutPhysicalMedium _ => digitalConsentSource

def Product.guard : Product → Guard
  | .renderedFinancialService e =>
    fact serviceSource "Tatsächlich erbrachte Leistung ist die einschlägige Dienstleistung aus diesem Vertrag" e
  | .digitalContentWithoutPhysicalMedium e =>
    fact digitalSource "Finanzierungshilfe betrifft die Lieferung genau dieses digitalen Inhalts ohne körperlichen Datenträger" e

inductive CrossReferenceReading where
  | unresolvedNumber
  | onlyWithdrawalRelatedLiteral
  | readingNumber17
  deriving Repr, BEq

def CrossReferenceReading.id : CrossReferenceReading → String
  | .unresolvedNumber => "357b-abs3-s4-nummer-offen"
  | .onlyWithdrawalRelatedLiteral => "357b-abs3-s4-versuch-nur-widerrufsbezogene-pflichtangaben"
  | .readingNumber17 => "357b-abs3-s4-versuch-mit-nummer-17"

structure FinancialDisclosures where
  contract : Identifiers
  subject : String
  document : String
  transmitted : Occurrence
  disclosureUnderArticle247Section12One : Evidence := .unknown
  includesWithdrawalProcedureOfSection6Two : Evidence := .unknown
  includesContractRateOfSection6OneNumber7 : Evidence := .unknown
  includesExistenceOfRightOfSection6OneNumber17 : Evidence := .unknown
  noticeConditionRetainsSeparateCompensationWarning : Evidence := .unknown
  availableByWithdrawalAtSharedTick : Evidence := .unknown
  deriving Repr

def FinancialDisclosures.article247 (a : FinancialDisclosures) (c : Case) (object : String)
    (profile : CrossReferenceReading) : Guard :=
  let (effect,effectAt) := c.context.effectTime remainingAidSource
  let available := match effectAt with
    | some atTime =>
      if a.transmitted.atTime == atTime then
        fact remainingAidSource "Bei gleicher Zeitmarke standen diese Pflichtangaben beim maßgeblichen Widerruf nachweislich bereits zur Verfügung"
          a.availableByWithdrawalAtSharedTick
      else .check "Zugeordnete Pflichtangaben standen vor dem rechtlich maßgeblichen Widerruf zur Verfügung"
        (a.transmitted.atTime < atTime)
    | none => gap remainingAidSource "Maßgeblicher Wirkungszeitpunkt des Widerrufs zur Prüfung des Informationsstands"
  .all [effect,available,
  .check "Bezeichnete Pflichtangaben betreffen denselben Verbraucher, Unternehmer und finanzierte Leistung"
    (a.contract == c.context.ref && a.subject == object && !object.isEmpty && !a.document.isEmpty && !a.transmitted.name.isEmpty),
  a.transmitted.observed c.context.withdrawal.asOf "Übermittelte Vertragsangaben nach Art. 247 EGBGB" [remainingAidSource],
  c.context.coherentEvent a.transmitted remainingAidSource,
  fact remainingAidSource "Die bereitgestellten Vertragsangaben und der rechtlich erforderliche Zeitpunkt sind nach Art. 247 § 12 Abs. 1 für diesen Vertrag zugeordnet"
    a.disclosureUnderArticle247Section12One,
  fact remainingAidSource "Unterlagen enthalten die zugrunde gelegten Angaben zur Frist und Ausübung nach Art. 247 § 6 Abs. 2"
    a.includesWithdrawalProcedureOfSection6Two,
  match profile with
  | .onlyWithdrawalRelatedLiteral =>
    .assumed "Künstliches Profil berücksichtigt den Zusatz zum Widerrufsrecht und § 6 Abs. 2. Nr. 7 ist im belegten Wortlaut der Sollzins." true [remainingAidSource]
  | .readingNumber17 =>
    .all [.assumed "Künstliches Profil verlangt zusätzlich die Angabe zum Bestehen oder Nichtbestehen des Widerrufsrechts nach Nr. 17" true [remainingAidSource],
      fact remainingAidSource "Unterlagen weisen die Angabe nach Nr. 17 auf" a.includesExistenceOfRightOfSection6OneNumber17]
  | .unresolvedNumber =>
    .any [fact remainingAidSource "Die Angabe nach Nr. 17 ist vorhanden. Insoweit ändern die beiden untersuchten Lesarten das Ergebnis nicht."
      a.includesExistenceOfRightOfSection6OneNumber17,
      gap remainingAidSource "§ 357b Abs. 3 Satz 4 nennt die Sollzinsnummer 7. Ob zusätzlich die Widerrufsangabe nach Nr. 17 erforderlich ist, bleibt offen."]]

def FinancialDisclosures.recordedNr7 (a : FinancialDisclosures) (c : Case) : Guard := .all [
  .check "Die Angaben zu Nr. 7 stammen aus diesem Vertragsdokument" (a.contract == c.context.ref && !a.document.isEmpty),
  a.transmitted.observed c.context.withdrawal.asOf "Zugeordnetes Dokument mit Pflichtangaben" [remainingAidSource],
  c.context.coherentEvent a.transmitted remainingAidSource,
  fact remainingAidSource "Die zitierte Nr. 7 betrifft den Sollzins und dessen Anpassung. Die Angaben hierzu sind dokumentiert."
    a.includesContractRateOfSection6OneNumber7]

inductive CompensationRoute where
  | directly
  | corresponding (profile : CrossReferenceReading) (information : FinancialDisclosures)
  deriving Repr

structure Supplied where
  performance : ActualPortion
  product : Product
  warning : Warning
  consent : ConsumerMessage
  deriving Repr

def Supplied.warningGiven (p : Supplied) (c : Case) : Guard :=
  p.warning.beforeContractStatement c p.performance.subject p.product.warningSource

def Supplied.earlyConsent (p : Supplied) (c : Case) : Guard := .all [
  p.consent.bound c.context p.performance.subject p.product.consentSource
    "Verbraucher hat dem Beginn genau dieser Leistung vor Ablauf der Widerrufsfrist ausdrücklich zugestimmt",
  p.consent.before p.performance.started p.product.consentSource]

def Supplied.route (p : Supplied) (c : Case) : CompensationRoute → Guard
  | .directly => match p.product with
    | .renderedFinancialService _ => c.serviceRoute
    | .digitalContentWithoutPhysicalMedium _ => c.exceptedAid
  | .corresponding profile information => .all [
    c.otherAid,information.article247 c p.performance.subject profile,
    linkedEventDates information.transmitted p.consent.declared c.context.withdrawal.asOf remainingAidSource,
    linkedEventDates information.transmitted p.performance.started c.context.withdrawal.asOf remainingAidSource,
    linkedEventDates information.transmitted p.performance.lastRendered c.context.withdrawal.asOf remainingAidSource]

def Supplied.owed (p : Supplied) (c : Case) (basis : CompensationRoute) : Guard :=
  let source := p.product.source
  let asOf := c.context.withdrawal.asOf
  let particularWarning := Guard.all [p.warningGiven c,
    linkedEventDates p.warning.taught p.consent.declared asOf source,
    linkedEventDates p.warning.taught p.performance.started asOf source,
    linkedEventDates p.warning.taught p.performance.lastRendered asOf source]
  let consequenceWarning := match basis with
    | .directly => particularWarning
    | .corresponding _ information => match information.noticeConditionRetainsSeparateCompensationWarning with
      | .yes => .all [particularWarning,linkedEventDates information.transmitted p.warning.taught asOf source]
      | .no => .assumed "Fallbezogene Auslegungsannahme ersetzt auch die gesonderte Wertersatzwarnung" true [remainingAidSource]
      | other => fact remainingAidSource "Es ist offen oder streitig, ob bei entsprechender Anwendung eine separate Rechtsfolgenwarnung erforderlich bleibt" other
  .all [p.route c basis,p.product.guard,p.performance.upToWithdrawal c.context source,
    consequenceWarning,p.earlyConsent c,
    linkedEventDates p.consent.declared p.performance.lastRendered asOf source]

inductive Consideration where
  | fixed (cents : Datum Nat)
  | noContractDetermination (established : Evidence)
  | unknown | disputed
  deriving Repr

def Consideration.cents : Consideration → Datum Nat
  | .fixed cents => cents
  | .noContractDetermination _ | .unknown => .unknown
  | .disputed => .disputed

def Consideration.fixedInAgreement : Consideration → Guard
  | .fixed _ => .top
  | .noContractDetermination e =>
    .deny (fact considerationSource "Vertrag bestimmt nach vollständiger Prüfung keine Gegenleistung" e)
  | .unknown => gap considerationSource "Vertraglich bestimmte Gegenleistung"
  | .disputed => fact considerationSource "Gegenleistungsabrede ist streitig" .disputed

structure Appraisal where
  share : Portion
  consideration : Consideration
  totalPriceDisproportionate : Evidence := .unknown
  marketCentsForThisShare : Datum Nat := .unknown
  marketValueExactlyForThisActualSupply : Evidence := .unknown
  deriving Repr

def Appraisal.agreed (a : Appraisal) (p : Supplied) (c : Case) (basis : CompensationRoute) : Guard × Option PreciseCents :=
  let (proportion,quantity) := a.share.amount c.context p.performance.subject considerationSource a.consideration.cents
  let g := Guard.all [p.owed c basis,a.consideration.fixedInAgreement,
    .deny (fact marketSource "Vereinbarter Gesamtpreis ist nach rechtlicher Prüfung unverhältnismäßig hoch"
      a.totalPriceDisproportionate),proportion]
  (g,if g.established then quantity else none)

def Appraisal.market (a : Appraisal) (p : Supplied) (c : Case) (basis : CompensationRoute) : Guard × Option PreciseCents :=
  let g := Guard.all [p.owed c basis,a.consideration.fixedInAgreement,
    highPriceConsistent a.consideration.cents a.totalPriceDisproportionate marketSource,
    fact marketSource "Vereinbarter Gesamtpreis ist nach rechtlicher Prüfung unverhältnismäßig hoch" a.totalPriceDisproportionate,
    .check "Die Marktwertermittlung vergleicht den bereits erbrachten Anteil aus genau demselben Vertrag"
      (a.share.contract == c.context.ref && a.share.subject == p.performance.subject),
    fact marketSource "Der Marktwert gehört genau zur erbrachten Teilleistung" a.marketValueExactlyForThisActualSupply,
    a.marketCentsForThisShare.checked "Marktwert dieses Leistungsanteils in Cent" [marketSource] (fun _ => .top)]
  (g,if g.established then a.marketCentsForThisShare.value?.map PreciseCents.ofNat else none)

def Appraisal.otherMeasure (a : Appraisal) (p : Supplied) (c : Case) (basis : CompensationRoute) : Guard := .all [
  p.owed c basis,.deny a.consideration.fixedInAgreement,
  gap considerationSource "Eine Bewertung ohne vertraglich bestimmte Gegenleistung ist außerhalb der implementierten Berechnung"]

structure Interest where
  contract : Identifiers
  payment : Occurrence
  repayment : Occurrence
  singleBalancedDisbursementAndRepayment : Evidence := .unknown
  principalCents : Datum Nat := .unknown
  annualBasisPoints : Datum Nat := .unknown
  agreedDayCount : Datum Nat := .unknown
  countedDaysBetweenPaymentAndRepayment : Datum Nat := .unknown
  calculationBasisMatchesThisAgreementAndSettlement : Evidence := .unknown
  deriving Repr

def Interest.rateApplies (i : Interest) (c : Case) : Guard := .all [
  c.loanRoute interestSource,
  .check "Auszahlung und Sollzins gehören zum selben Verbraucherdarlehen"
    (i.contract == c.context.ref && !i.payment.name.isEmpty),
  i.payment.observed c.context.withdrawal.asOf "Tatsächliche Auszahlung des Darlehens" [interestSource],
  c.context.coherentEvent i.payment interestSource,
  .check "Auszahlung des bezeichneten Darlehens liegt beim oder nach dem Vertragsschluss"
    (c.context.withdrawal.contract.atTime ≤ i.payment.atTime),
  i.annualBasisPoints.checked "Vereinbarter fester jährlicher Sollzinssatz in Basispunkten" [interestSource] (fun _ => .top)]

def Interest.cashFlow (i : Interest) (c : Case) : Guard :=
  let asOf := c.context.withdrawal.asOf
  .all [i.rateApplies c,
    .check "Die zugeordnete Rückzahlung ist bezeichnet" !i.repayment.name.isEmpty,
    i.repayment.observed asOf "Tatsächliche Rückzahlung des Darlehens" [interestSource],
    c.context.coherentEvent i.repayment interestSource,
    linkedEventDates i.payment i.repayment asOf interestSource,
    .check "Rückzahlung des bezeichneten Darlehens liegt frühestens bei der Auszahlung" (i.payment.atTime ≤ i.repayment.atTime),
    fact interestSource "Belege weisen eine einzelne durchgehende Valutierung mit vollständiger Rückzahlung für die Zinsberechnung aus"
      i.singleBalancedDisbursementAndRepayment]

def Interest.baseline (i : Interest) (c : Case) : Guard × Option PreciseCents :=
  let g := Guard.all [i.cashFlow c,
    fact interestSource "Fester Sollzins, Zinstagekonvention und tagesbezogene Berechnungsbasis sind für diese Auszahlung und Rückzahlung festgelegt"
      i.calculationBasisMatchesThisAgreementAndSettlement,
    i.principalCents.checked "Nachgewiesener ausgezahlter und zurückgezahlter Darlehensbetrag in Cent" [interestSource]
      (fun p => .check "Positive Darlehensvaluta für den bezeichneten Zinszeitraum" (0 < p)),
    i.agreedDayCount.checked "Vereinbarter Nenner für die Jahreszinsrechnung" [interestSource]
      (fun n => .check "Vereinbarter Jahresnenner ist positiv" (0 < n)),
    i.countedDaysBetweenPaymentAndRepayment.checked "Zinstage nach der zugeordneten vertraglichen Konvention" [interestSource]
      (fun n => if i.payment.atTime == i.repayment.atTime && 0 < n then
        fact interestSource "Positiver Zinstagesaldo für identische Auszahlung und Rückzahlung ist widersprüchlich" .disputed
        else .top)]
  (g,if !g.established then none else do
    let principal ← i.principalCents.value?
    let rate ← i.annualBasisPoints.value?
    let yearDays ← i.agreedDayCount.value?
    let settlementDays ← i.countedDaysBetweenPaymentAndRepayment.value?
    PreciseCents.fromRatio (principal * rate * settlementDays) (10000 * yearDays))

structure UseValuation where
  contract : Identifiers
  paymentId : String
  repaymentId : String
  valueInCents : Datum Nat := .unknown
  proofForUseDuringExactlyThisInterval : Evidence := .unknown
  deriving Repr

inductive MortgageUse where
  | measured (details : UseValuation)
  | lowerNotProved (recordComplete : Evidence)
  | unknown | disputed
  deriving Repr

def MortgageUse.lower (use : MortgageUse) (i : Interest) (c : Case) : Guard × Option PreciseCents :=
  let (interest,amount) := i.baseline c
  let (found,value) := match use with
    | .measured u =>
      (.all [
        if u.contract == c.context.ref && u.paymentId == i.payment.name && u.repaymentId == i.repayment.name then .top
        else gap mortgageProofSource "Der Wertbeleg ist diesem Kredit und genau der konkreten Auszahlung und Rückzahlung zugeordnet",
        fact mortgageProofSource "Gebrauchsvorteil für genau diesen Zeitraum ist rechtlich nachgewiesen"
          u.proofForUseDuringExactlyThisInterval,
        u.valueInCents.checked "Nachgewiesener Wert des Gebrauchsvorteils in Cent" [mortgageProofSource] (fun _ => .top)],
        u.valueInCents.value?)
    | .lowerNotProved .yes => (.bottom,none)
    | .lowerNotProved .disputed | .disputed => (fact mortgageProofSource "Nachweis des Gebrauchsvorteils ist streitig" .disputed,none)
    | .lowerNotProved _ | .unknown => (gap mortgageProofSource "Nachweis eines niedrigeren Gebrauchsvorteils ist offen",none)
  let g := Guard.all [c.formedLoan mortgageProofSource ConsumerLoanScope.Facts.immovable,interest,found,
    match value,amount with
    | some v,some a => .check "Nachgewiesener Gebrauchsvorteil liegt unter dem Sollzinsbetrag" (v * a.denominator < a.numerator)
    | _,_ => gap mortgageProofSource "Vergleich des nachgewiesenen Gebrauchsvorteils mit dem Sollzinsbetrag"]
  (g,if g.established then value.map PreciseCents.ofNat else none)

def Interest.baselinePayable (i : Interest) (c : Case) (use : MortgageUse) : Guard × Option PreciseCents :=
  let (lower,_) := use.lower i c
  let (interests,amount) := i.baseline c
  let g := Guard.all [interests,.any [
    c.formedLoan interestSource ConsumerLoanScope.Facts.general,
    .all [c.formedLoan mortgageLimitSource ConsumerLoanScope.Facts.immovable,.deny lower]]]
  (g,if g.established then amount else none)

def MortgageUse.displacesInterest (use : MortgageUse) (i : Interest) (c : Case) : Guard × Option PreciseCents :=
  let (lower,amount) := use.lower i c
  let g := Guard.all [lower,.fact "Der niedrigere belegte Gebrauchsvorteil begrenzt den Sollzinsbetrag" .yes [mortgageLimitSource]]
  (g,if g.established then amount else none)

structure PublicExpense where
  contract : Identifiers
  recipient : String
  expense : Occurrence
  amount : Datum Nat := .unknown
  paidByThisLenderForThisLoan : Evidence := .unknown
  recipientIsPublicBody : Evidence := .unknown
  recoverable : Evidence := .unknown
  deriving Repr

def PublicExpense.reimbursable (a : PublicExpense) (c : Case) : Guard × Option PreciseCents :=
  let g := Guard.all [c.loanRoute publicExpenseSource,
    .check "Ausgabe und Empfänger sind eindeutig dem betroffenen Verbraucherdarlehen zugeordnet"
      (a.contract == c.context.ref && !a.recipient.isEmpty && !a.expense.name.isEmpty),
    a.expense.observed c.context.withdrawal.asOf "Aufwendung wurde tatsächlich erbracht" [publicExpenseSource],
    c.context.coherentEvent a.expense publicExpenseSource,
    fact publicExpenseSource "Aufwendung wurde vom Darlehensgeber für genau diesen Kredit gezahlt" a.paidByThisLenderForThisLoan,
    fact publicExpenseSource "Zahlung ging an eine öffentliche Stelle" a.recipientIsPublicBody,
    .deny (fact publicExpenseSource "Darlehensgeber kann genau diese Zahlung zurückverlangen" a.recoverable),
    a.amount.checked "Bezifferte Höhe der Aufwendung in Cent" [publicExpenseSource] (fun _ => .top)]
  (g,if g.established then a.amount.value?.map PreciseCents.ofNat else none)

end GermanLegalLean.BGB.FinancialWithdrawalCompensation
