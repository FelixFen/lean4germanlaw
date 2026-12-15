import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GmbHG.CapitalMaintenance

open BGB (Branch Package PackageCase)

abbrev claimAnnualSurplusSource := "gmbh.29.1.1.claim-to-annual-surplus"
abbrev claimBalanceSheetProfitSource := "gmbh.29.1.2.claim-to-balance-sheet-profit"
abbrev distributionProRataSource := "gmbh.29.3.1.distribution-pro-rata-to-shares"
abbrev otherDistributionMeasureSource := "gmbh.29.3.2.other-distribution-measure-in-contract"
abbrev requiredCapitalSource := "gmbh.30.1.1.required-capital-must-not-be-paid-out"
abbrev capitalExceptionAgreementSource := "gmbh.30.1.2.exception-domination-or-full-value-claim"
abbrev capitalExceptionLoanSource := "gmbh.30.1.3.exception-shareholder-loan-repayment"
abbrev nachschussRepaymentSource := "gmbh.30.2.1.nachschuss-repayment-unless-needed-for-loss-coverage"
abbrev nachschussTimingSource := "gmbh.30.2.2.nachschuss-repayment-after-three-months"
abbrev refundViolatingSource := "gmbh.31.1.1.refund-payments-violating-section-30"
abbrev goodFaithLimitSource := "gmbh.31.2.1.good-faith-refund-limited-to-creditor-satisfaction"
abbrev otherShareholdersSource := "gmbh.31.3.1.other-shareholders-liable-if-not-obtainable-from-recipient"
abbrev limitationSource := "gmbh.31.5.1.limitation-ten-years-and-five-years"
abbrev goodFaithProfitSource := "gmbh.32.1.no-repayment-of-good-faith-profit-shares"
abbrev unpaidOwnSharesSource := "gmbh.33.1.1.no-acquisition-or-pledge-of-not-fully-paid-own-shares"
abbrev ownSharesReserveSource := "gmbh.33.2.1.fully-paid-own-shares-acquisition-reserve-test"
abbrev ownSharesPledgeSource := "gmbh.33.2.2.pledge-of-own-shares-capped-at-assets-above-capital"
abbrev ownSharesBreachSource := "gmbh.33.2.3.breach-leaves-acquisition-effective-obligatory-transaction-void"
abbrev redemptionContractSource := "gmbh.34.1.1.redemption-only-if-permitted-by-contract"
abbrev redemptionWithoutConsentSource := "gmbh.34.2.1.nonconsensual-redemption-prerequisites-must-preexist"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

/-- Feststellungen zu Ergebnisverwendung, Kapitalerhaltung, Erstattung,
    eigenen Geschäftsanteilen und Einziehung (§§ 29–34 GmbHG).
    Beträge sind Nat; unbestimmte Rechtsbegriffe sind `Evidence`. -/
structure Facts where
  company : String := "Beispiel-GmbH"
  distributableBase : Nat := 0
  balanceSheetProfit : Nat := 0
  distributionExcluded : Evidence := .unknown
  partialResultAppropriationOrReserveDissolution : Evidence := .unknown
  shareA : Nat := 0
  shareB : Nat := 0
  totalShares : Nat := 0
  distributionPool : Nat := 0
  payoutShareA : Nat := 0
  payoutShareB : Nat := 0
  contractOtherMeasureSet : Evidence := .unknown
  assetsBeforePayout : Nat := 0
  requiredCapitalAssets : Nat := 0
  payoutAmount : Nat := 0
  payoutToShareholder : Evidence := .unknown
  dominationOrProfitTransferAgreement : Evidence := .unknown
  fullValueCounterOrRefundClaim : Evidence := .unknown
  shareholderLoanRepayment : Evidence := .unknown
  nachschussAmount : Nat := 0
  nachschussNotNeededForLossCoverage : Evidence := .unknown
  monthsSinceNachschussAnnouncement : Nat := 0
  violatingPaymentAmount : Nat := 0
  paymentViolatingSection30 : Evidence := .unknown
  recipientGoodFaith : Evidence := .unknown
  refundAmount : Nat := 0
  creditorSatisfactionNeededAmount : Nat := 0
  notObtainableFromRecipient : Evidence := .unknown
  limitationBasisParagraph : Nat := 0
  elapsedYearsSincePayment : Nat := 0
  section31PreconditionPresent : Evidence := .unknown
  receivedGoodFaithProfitShares : Evidence := .unknown
  profitShareAmount : Nat := 0
  ownShareNominalAmount : Nat := 0
  ownSharePaidAmount : Nat := 0
  acquisitionCost : Nat := 0
  freeExcessAssets : Nat := 0
  reserveFormableWithoutReducingCapital : Evidence := .unknown
  securedAmount : Nat := 0
  pledgedShareValue : Nat := 0
  assetsAboveCapital : Nat := 0
  ownShareTransactionAttempted : Evidence := .unknown
  redemptionPermittedInContract : Evidence := .unknown
  redemptionPrerequisitesPreexistingInContract : Evidence := .unknown
  redemptionConsentGiven : Evidence := .unknown
  deriving Repr

/-- Die Auszahlung würde in das zur Erhaltung des Stammkapitals erforderliche Vermögen eingreifen. -/
def touchesRequiredCapital (f : Facts) : Bool :=
  decide (0 < f.payoutAmount ∧ f.assetsBeforePayout - f.payoutAmount < f.requiredCapitalAssets)

/-- Auszahlungen an zwei Gesellschafter im Verhältnis ihrer Geschäftsanteile:
    `payout_i * totalShares = share_i * distributionPool`. -/
def proRataCheck (f : Facts) : Bool :=
  decide (0 < f.totalShares ∧ f.shareA + f.shareB = f.totalShares ∧ 0 < f.distributionPool ∧
    f.payoutShareA * f.totalShares = f.shareA * f.distributionPool ∧
    f.payoutShareB * f.totalShares = f.shareB * f.distributionPool ∧
    f.payoutShareA + f.payoutShareB = f.distributionPool)

/-- Der Geschäftsanteil ist vollständig eingezahlt. -/
def fullyPaidOwnShare (f : Facts) : Bool :=
  decide (0 < f.ownShareNominalAmount ∧ f.ownShareNominalAmount ≤ f.ownSharePaidAmount)

/-- Pfandgrenze des § 33 Abs. 2 Satz 2: der niedrigere der beiden Beträge. -/
def pledgeCapAmount (f : Facts) : Nat :=
  Nat.min f.securedAmount f.pledgedShareValue

/-! ## § 29 Ergebnisverwendung -/

def Facts.distributionClaim (f : Facts) : Guard := .all [
  .neg (fact claimAnnualSurplusSource "Der Betrag ist nicht von der Verteilung ausgeschlossen" f.distributionExcluded),
  .check "Ein verteillbarer Betrag ist festgestellt" (decide (0 < f.distributableBase))]

def Facts.balanceSheetProfitClaim (f : Facts) : Guard := .all [
  fact claimBalanceSheetProfitSource "Die Bilanz wurde unter Berücksichtigung teilweiser Ergebnisverwendung aufgestellt oder Rücklagen wurden aufgelöst"
    f.partialResultAppropriationOrReserveDissolution,
  .check "Ein Bilanzgewinn ist festgestellt" (decide (0 < f.balanceSheetProfit))]

def Facts.distributionProRata (f : Facts) : Guard :=
  .check "Die Auszahlungen entsprechen dem Verhältnis der Geschäftsanteile" (proRataCheck f)

def Facts.otherDistributionMeasure (f : Facts) : Guard := .all [
  fact otherDistributionMeasureSource "Ein anderer Maßstab der Verteilung ist im Gesellschaftsvertrag festgesetzt" f.contractOtherMeasureSet,
  .check "Ein zu verteilender Betrag ist festgestellt" (decide (0 < f.distributionPool))]

/-! ## § 30 Kapitalerhaltung und Nachschüsse -/

def Facts.capitalMustNotBePaidOut (f : Facts) : Guard := .all [
  fact requiredCapitalSource "Die Auszahlung erfolgt an einen Gesellschafter" f.payoutToShareholder,
  .check "Die Auszahlung greift in das erforderliche Vermögen ein" (touchesRequiredCapital f),
  .neg (.any [
    fact capitalExceptionAgreementSource "Ein Beherrschungs- oder Gewinnabführungsvertrag besteht" f.dominationOrProfitTransferAgreement,
    fact capitalExceptionAgreementSource "Ein vollwertiger Gegenleistungs- oder Rückgewähranspruch deckt die Leistung" f.fullValueCounterOrRefundClaim,
    fact capitalExceptionLoanSource "Die Rückgewähr eines Gesellschafterdarlehens oder einer wirtschaftlich entsprechenden Forderung erfolgt" f.shareholderLoanRepayment])]

def Facts.capitalExceptionAgreementOrFullValue (f : Facts) : Guard := .all [
  .any [
    fact capitalExceptionAgreementSource "Ein Beherrschungs- oder Gewinnabführungsvertrag besteht" f.dominationOrProfitTransferAgreement,
    fact capitalExceptionAgreementSource "Ein vollwertiger Gegenleistungs- oder Rückgewähranspruch deckt die Leistung" f.fullValueCounterOrRefundClaim],
  .check "Die Auszahlung greift in das erforderliche Vermögen ein" (touchesRequiredCapital f)]

def Facts.capitalExceptionShareholderLoan (f : Facts) : Guard := .all [
  fact capitalExceptionLoanSource "Die Rückgewähr eines Gesellschafterdarlehens oder einer wirtschaftlich entsprechenden Forderung erfolgt" f.shareholderLoanRepayment,
  .check "Die Auszahlung greift in das erforderliche Vermögen ein" (touchesRequiredCapital f)]

def Facts.nachschussRepaymentAllowed (f : Facts) : Guard := .all [
  fact nachschussRepaymentSource "Die Nachschüsse sind zur Deckung eines Verlustes am Stammkapital nicht erforderlich" f.nachschussNotNeededForLossCoverage,
  .check "Ein zurückzuzahlender Nachschuss ist festgestellt" (decide (0 < f.nachschussAmount))]

def Facts.nachschussRepaymentTimingSatisfied (f : Facts) : Guard := .all [
  .check "Seit der Bekanntmachung des Rückzahlungsbeschlusses sind drei Monate abgelaufen" (decide (3 ≤ f.monthsSinceNachschussAnnouncement)),
  .check "Ein zurückzuzahlender Nachschuss ist festgestellt" (decide (0 < f.nachschussAmount))]

/-! ## § 31 Erstattung, § 32 Gewinn -/

def Facts.refundOwedForViolatingPayment (f : Facts) : Guard := .all [
  fact refundViolatingSource "Die Zahlung wurde dem § 30 zuwider geleistet" f.paymentViolatingSection30,
  .check "Ein zu erstattender Betrag ist festgestellt" (decide (0 < f.violatingPaymentAmount))]

def Facts.goodFaithRefundLimited (f : Facts) : Guard := .all [
  fact refundViolatingSource "Die Zahlung wurde dem § 30 zuwider geleistet" f.paymentViolatingSection30,
  fact goodFaithLimitSource "Der Empfänger war in gutem Glauben" f.recipientGoodFaith,
  .check "Die verlangte Erstattung geht über den Gläubigerbedarf nicht hinaus" (decide (0 < f.refundAmount ∧ f.refundAmount ≤ f.creditorSatisfactionNeededAmount))]

def Facts.otherShareholdersLiable (f : Facts) : Guard := .all [
  fact refundViolatingSource "Die Zahlung wurde dem § 30 zuwider geleistet" f.paymentViolatingSection30,
  fact otherShareholdersSource "Die Erstattung ist vom Empfänger nicht zu erlangen" f.notObtainableFromRecipient,
  .check "Ein zur Gläubigerbefriedigung erforderlicher Betrag ist festgestellt" (decide (0 < f.violatingPaymentAmount ∧ 0 < f.creditorSatisfactionNeededAmount))]

def Facts.limitationNotExpired (f : Facts) : Guard := .all [
  .check "Eine Zahlung, deren Erstattung beansprucht wird, ist festgestellt" (decide (0 < f.violatingPaymentAmount)),
  .any [
    .check "Anspruch aus Absatz 1: zehn Jahre sind nicht abgelaufen" (decide (f.limitationBasisParagraph = 1 ∧ f.elapsedYearsSincePayment ≤ 10)),
    .check "Anspruch aus Absatz 3: fünf Jahre sind nicht abgelaufen" (decide (f.limitationBasisParagraph = 3 ∧ f.elapsedYearsSincePayment ≤ 5))]]

def Facts.noRepaymentGoodFaithProfit (f : Facts) : Guard := .all [
  .neg (fact goodFaithProfitSource "Die Voraussetzung des § 31 Abs. 1 liegt vor" f.section31PreconditionPresent),
  fact goodFaithProfitSource "Beträge wurden in gutem Glauben als Gewinnanteile bezogen" f.receivedGoodFaithProfitShares,
  .check "Ein bezogener Gewinnanteil ist festgestellt" (decide (0 < f.profitShareAmount))]

/-! ## § 33 Eigene Geschäftsanteile -/

def Facts.unpaidOwnSharesProhibited (f : Facts) : Guard :=
  .check "Die Einlage auf den eigenen Geschäftsanteil ist noch nicht vollständig geleistet" (decide (0 < f.ownShareNominalAmount ∧ f.ownSharePaidAmount < f.ownShareNominalAmount))

def Facts.ownShareAcquisitionWithReserve (f : Facts) : Guard := .all [
  .check "Die Einlage auf den eigenen Geschäftsanteil ist vollständig geleistet" (fullyPaidOwnShare f),
  fact ownSharesReserveSource "Eine Rücklage in Höhe der Aufwendungen für den Erwerb könnte ohne Minderung von Stammkapital oder gebundener Rücklage gebildet werden" f.reserveFormableWithoutReducingCapital,
  .check "Die Aufwendungen für den Erwerb übersteigen die freien Mittel nicht" (decide (0 < f.acquisitionCost ∧ f.acquisitionCost ≤ f.freeExcessAssets))]

def Facts.ownSharePledgeWithinCap (f : Facts) : Guard := .all [
  .check "Die Einlage auf den eigenen Geschäftsanteil ist vollständig geleistet" (fullyPaidOwnShare f),
  .check "Der gesicherte Betrag überschreitet das Vermögen über dem Stammkapital nicht" (decide (0 < pledgeCapAmount f ∧ pledgeCapAmount f ≤ f.assetsAboveCapital))]

def Facts.breachOfOwnShareRules (f : Facts) : Guard := .all [
  fact ownSharesBreachSource "Die Gesellschaft erwirbt oder nimmt einen eigenen Geschäftsanteil als Pfand" f.ownShareTransactionAttempted,
  .check "Die Rücklagenvoraussetzung für den Erwerb ist nicht eingehalten" (decide (0 < f.acquisitionCost ∧ f.freeExcessAssets < f.acquisitionCost))]

/-! ## § 34 Einziehung -/

def Facts.redemptionOnlyWithContractClause (f : Facts) : Guard := .all [
  fact redemptionContractSource "Die Einziehung ist im Gesellschaftsvertrag zugelassen" f.redemptionPermittedInContract,
  .check "Ein Geschäftsanteil ist festgestellt" (decide (0 < f.ownShareNominalAmount))]

def Facts.redemptionWithoutConsent (f : Facts) : Guard := .all [
  fact redemptionWithoutConsentSource "Die Voraussetzungen der Einziehung waren vor dem Erwerb des Anteils im Gesellschaftsvertrag festgesetzt" f.redemptionPrerequisitesPreexistingInContract,
  .neg (fact redemptionWithoutConsentSource "Der Anteilsberechtigte hat der Einziehung zugestimmt" f.redemptionConsentGiven),
  .check "Ein Geschäftsanteil ist festgestellt" (decide (0 < f.ownShareNominalAmount))]

/-- Fallbefunde zu §§ 29–34 GmbHG. -/
def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gmbh-29-distribution-claim", [claimAnnualSurplusSource], f.company,
     "Die Gesellschafter haben Anspruch auf den Jahresüberschuss zuzüglich Gewinnvortrag und abzüglich Verlustvortrag, soweit der Betrag nicht ausgeschlossen ist", f.distributionClaim, none⟩,
   ⟨"gmbh-29-balance-sheet-profit-claim", [claimBalanceSheetProfitSource], f.company,
     "Die Gesellschafter haben abweichend von Satz 1 Anspruch auf den Bilanzgewinn", f.balanceSheetProfitClaim, none⟩,
   ⟨"gmbh-29-distribution-pro-rata", [distributionProRataSource], f.company,
     "Die Verteilung erfolgt nach dem Verhältnis der Geschäftsanteile", f.distributionProRata, none⟩,
   ⟨"gmbh-29-other-distribution-measure", [otherDistributionMeasureSource], f.company,
     "Ein anderer Maßstab der Verteilung ist im Gesellschaftsvertrag festgesetzt", f.otherDistributionMeasure, none⟩,
   ⟨"gmbh-30-capital-must-not-be-paid-out", [requiredCapitalSource, capitalExceptionAgreementSource, capitalExceptionLoanSource], f.company,
     "Das zur Erhaltung des Stammkapitals erforderliche Vermögen darf nicht an die Gesellschafter ausgezahlt werden", f.capitalMustNotBePaidOut, none⟩,
   ⟨"gmbh-30-capital-exception-agreement-or-full-value", [capitalExceptionAgreementSource], f.company,
     "§ 30 Abs. 1 Satz 1 gilt wegen eines Beherrschungs- oder Gewinnabführungsvertrags oder eines vollwertigen Gegenleistungs- oder Rückgewähranspruchs nicht", f.capitalExceptionAgreementOrFullValue, none⟩,
   ⟨"gmbh-30-capital-exception-shareholder-loan", [capitalExceptionLoanSource], f.company,
     "§ 30 Abs. 1 Satz 1 ist auf die Rückgewähr des Gesellschafterdarlehens nicht anzuwenden", f.capitalExceptionShareholderLoan, none⟩,
   ⟨"gmbh-30-nachschuss-repayment-allowed", [nachschussRepaymentSource], f.company,
     "Die Nachschüsse können zurückgezahlt werden, soweit sie nicht zur Deckung eines Verlustes am Stammkapital erforderlich sind", f.nachschussRepaymentAllowed, none⟩,
   ⟨"gmbh-30-nachschuss-repayment-timing", [nachschussTimingSource], f.company,
     "Die Drei-Monats-Frist seit der Bekanntmachung des Rückzahlungsbeschlusses ist abgelaufen", f.nachschussRepaymentTimingSatisfied, none⟩,
   ⟨"gmbh-31-refund-owed", [refundViolatingSource], f.company,
     "Die dem § 30 zuwider geleistete Zahlung muss der Gesellschaft erstattet werden", f.refundOwedForViolatingPayment, none⟩,
   ⟨"gmbh-31-good-faith-refund-limited", [refundViolatingSource, goodFaithLimitSource], f.company,
     "Von einem gutgläubigen Empfänger kann die Erstattung nur zur Befriedigung der Gesellschaftsgläubiger verlangt werden", f.goodFaithRefundLimited, none⟩,
   ⟨"gmbh-31-other-shareholders-liable", [refundViolatingSource, otherShareholdersSource], f.company,
     "Die übrigen Gesellschafter haften nach dem Verhältnis ihrer Geschäftsanteile, soweit die Erstattung vom Empfänger nicht zu erlangen ist", f.otherShareholdersLiable, none⟩,
   ⟨"gmbh-31-limitation-not-expired", [limitationSource], f.company,
     "Der Erstattungsanspruch ist innerhalb der Verjährungsfrist geltend zu machen", f.limitationNotExpired, none⟩,
   ⟨"gmbh-32-no-repayment-of-good-faith-profit", [goodFaithProfitSource], f.company,
     "Gutgläubig bezogene Gewinnanteile müssen nicht zurückgezahlt werden", f.noRepaymentGoodFaithProfit, none⟩,
   ⟨"gmbh-33-unpaid-own-shares-prohibited", [unpaidOwnSharesSource], f.company,
     "Nicht vollständig eingezahlte eigene Geschäftsanteile darf die Gesellschaft nicht erwerben oder als Pfand nehmen", f.unpaidOwnSharesProhibited, none⟩,
   ⟨"gmbh-33-own-share-acquisition-with-reserve", [ownSharesReserveSource], f.company,
     "Vollständig eingezahlte eigene Geschäftsanteile darf die Gesellschaft nur unter der Rücklagenvoraussetzung erwerben", f.ownShareAcquisitionWithReserve, none⟩,
   ⟨"gmbh-33-own-share-pledge-within-cap", [ownSharesPledgeSource], f.company,
     "Die Inpfandnahme eigener Geschäftsanteile hält die Grenze des über das Stammkapital hinaus vorhandenen Vermögens ein", f.ownSharePledgeWithinCap, none⟩,
   ⟨"gmbh-33-breach-of-own-share-rules", [ownSharesBreachSource], f.company,
     "Der Erwerb oder die Inpfandnahme bleibt wirksam, das schuldrechtliche Geschäft ist nichtig", f.breachOfOwnShareRules, none⟩,
   ⟨"gmbh-34-redemption-only-with-contract-clause", [redemptionContractSource], f.company,
     "Die Einziehung ist im Gesellschaftsvertrag zugelassen", f.redemptionOnlyWithContractClause, none⟩,
   ⟨"gmbh-34-redemption-without-consent", [redemptionWithoutConsentSource], f.company,
     "Die Einziehung ohne Zustimmung ist zulässig, weil ihre Voraussetzungen vorher im Gesellschaftsvertrag festgesetzt waren", f.redemptionWithoutConsent, none⟩]

namespace Examples

def lawful : Facts :=
  { company := "Beispiel-GmbH"
    distributableBase := 100000
    balanceSheetProfit := 0
    distributionExcluded := .no
    partialResultAppropriationOrReserveDissolution := .no
    shareA := 1
    shareB := 3
    totalShares := 4
    distributionPool := 100000
    payoutShareA := 25000
    payoutShareB := 75000
    contractOtherMeasureSet := .no
    assetsBeforePayout := 50000
    requiredCapitalAssets := 25000
    payoutAmount := 10000
    payoutToShareholder := .yes
    dominationOrProfitTransferAgreement := .no
    fullValueCounterOrRefundClaim := .no
    shareholderLoanRepayment := .no
    nachschussAmount := 1000
    nachschussNotNeededForLossCoverage := .yes
    monthsSinceNachschussAnnouncement := 3
    violatingPaymentAmount := 0
    paymentViolatingSection30 := .no
    recipientGoodFaith := .no
    refundAmount := 0
    creditorSatisfactionNeededAmount := 0
    notObtainableFromRecipient := .no
    limitationBasisParagraph := 1
    elapsedYearsSincePayment := 0
    section31PreconditionPresent := .no
    receivedGoodFaithProfitShares := .yes
    profitShareAmount := 5000
    ownShareNominalAmount := 1000
    ownSharePaidAmount := 1000
    acquisitionCost := 2000
    freeExcessAssets := 10000
    reserveFormableWithoutReducingCapital := .yes
    securedAmount := 3000
    pledgedShareValue := 4000
    assetsAboveCapital := 10000
    ownShareTransactionAttempted := .no
    redemptionPermittedInContract := .yes
    redemptionPrerequisitesPreexistingInContract := .yes
    redemptionConsentGiven := .no }

def payoutIntoRequiredCapital : Facts := { lawful with payoutAmount := 30000, paymentViolatingSection30 := .yes, violatingPaymentAmount := 30000 }

def fullValueException : Facts := { lawful with payoutAmount := 30000, fullValueCounterOrRefundClaim := .yes }

def shareholderLoanException : Facts := { lawful with payoutAmount := 30000, shareholderLoanRepayment := .yes }

def nachschussEarly : Facts := { lawful with monthsSinceNachschussAnnouncement := 2 }

def refundGoodFaith : Facts := { lawful with paymentViolatingSection30 := .yes, violatingPaymentAmount := 20000, recipientGoodFaith := .yes, refundAmount := 5000, creditorSatisfactionNeededAmount := 8000, notObtainableFromRecipient := .yes, section31PreconditionPresent := .yes, elapsedYearsSincePayment := 9 }

def balanceSheetAndOtherMeasure : Facts := { lawful with distributionExcluded := .unknown, partialResultAppropriationOrReserveDissolution := .yes, balanceSheetProfit := 90000, contractOtherMeasureSet := .yes, payoutShareA := 50000, payoutShareB := 50000 }

def unpaidOwnShares : Facts := { lawful with ownSharePaidAmount := 400, ownShareTransactionAttempted := .yes, acquisitionCost := 20000, reserveFormableWithoutReducingCapital := .no }

def openPayout : Facts := { lawful with payoutAmount := 30000, dominationOrProfitTransferAgreement := .unknown, fullValueCounterOrRefundClaim := .unknown, shareholderLoanRepayment := .unknown, redemptionPermittedInContract := .no, redemptionPrerequisitesPreexistingInContract := .no }

theorem lawful_distribution_nachschuss_and_good_faith_profit :
    lawful.distributionClaim.established ∧ lawful.distributionProRata.established ∧
    balanceSheetAndOtherMeasure.balanceSheetProfitClaim.established ∧
    balanceSheetAndOtherMeasure.otherDistributionMeasure.established ∧
    lawful.nachschussRepaymentAllowed.established ∧ lawful.nachschussRepaymentTimingSatisfied.established ∧
    nachschussEarly.nachschussRepaymentTimingSatisfied.established false ∧
    lawful.noRepaymentGoodFaithProfit.established := by decide

theorem capital_prohibition_and_exceptions :
    payoutIntoRequiredCapital.capitalMustNotBePaidOut.established ∧
    payoutIntoRequiredCapital.capitalExceptionAgreementOrFullValue.established false ∧
    fullValueException.capitalExceptionAgreementOrFullValue.established ∧
    fullValueException.capitalMustNotBePaidOut.established false ∧
    shareholderLoanException.capitalExceptionShareholderLoan.established ∧
    openPayout.capitalExceptionAgreementOrFullValue.established = false ∧
    openPayout.capitalMustNotBePaidOut.established = false := by decide

theorem refund_limitation_and_other_shareholders :
    refundGoodFaith.refundOwedForViolatingPayment.established ∧
    refundGoodFaith.goodFaithRefundLimited.established ∧
    refundGoodFaith.otherShareholdersLiable.established ∧
    refundGoodFaith.limitationNotExpired.established ∧
    ({ refundGoodFaith with elapsedYearsSincePayment := 11 } : Facts).limitationNotExpired.established false ∧
    ({ refundGoodFaith with limitationBasisParagraph := 3, elapsedYearsSincePayment := 5 } : Facts).limitationNotExpired.established ∧
    ({ refundGoodFaith with limitationBasisParagraph := 3, elapsedYearsSincePayment := 6 } : Facts).limitationNotExpired.established false := by decide

theorem own_shares_and_redemption :
    lawful.ownShareAcquisitionWithReserve.established ∧
    lawful.ownSharePledgeWithinCap.established ∧
    unpaidOwnShares.unpaidOwnSharesProhibited.established ∧
    unpaidOwnShares.breachOfOwnShareRules.established ∧
    unpaidOwnShares.ownShareAcquisitionWithReserve.established false ∧
    lawful.redemptionOnlyWithContractClause.established ∧
    lawful.redemptionWithoutConsent.established ∧
    ({ lawful with redemptionPermittedInContract := .no } : Facts).redemptionOnlyWithContractClause.established false ∧
    ({ lawful with redemptionPrerequisitesPreexistingInContract := .no } : Facts).redemptionWithoutConsent.established false := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"gmbh-capital-" ++ id, description, findings, none, [],
    ["Die Beträge und die als Evidence erfassten Voraussetzungen sind festgestellt; die Bewertung der Vollwertigkeit und der Erforderlichkeit ist nicht Teil der Rechnung."]⟩

def cases : List PackageCase := [
  demo "lawful-distribution" "Gesetzmäßige Verteilung nach Geschäftsanteilen, Nachschussrückzahlung nach drei Monaten, Erwerb voll eingezahlter eigener Anteile unter der Rücklagenvoraussetzung und vertraglich zugelassene Einziehung."
    lawful.findings,
  demo "payout-into-required-capital" "Die Auszahlung an einen Gesellschafter greift in das zur Erhaltung des Stammkapitals erforderliche Vermögen ein."
    payoutIntoRequiredCapital.findings,
  demo "full-value-exception" "Die Auszahlung in das erforderliche Vermögen ist durch einen vollwertigen Rückgewähranspruch gedeckt."
    fullValueException.findings,
  demo "shareholder-loan-exception" "Die Zahlung ist die Rückgewähr eines Gesellschafterdarlehens."
    shareholderLoanException.findings,
  demo "nachschuss-two-months" "Die Nachschussrückzahlung wird zwei Monate nach der Bekanntmachung des Rückzahlungsbeschlusses verlangt."
    nachschussEarly.findings,
  demo "refund-good-faith" "Erstattung einer gegen § 30 verstoßenden Zahlung an einen gutgläubigen Empfänger, begrenzt auf den Bedarf der Gesellschaftsgläubiger."
    refundGoodFaith.findings,
  demo "balance-sheet-profit-and-other-measure" "Bilanzgewinnanspruch bei teilweiser Ergebnisverwendung und vertraglich festgesetzter anderer Verteilungsmaßstab."
    balanceSheetAndOtherMeasure.findings,
  demo "own-shares-unpaid-and-breach" "Erwerb eines nicht vollständig eingezahlten eigenen Geschäftsanteils ohne eingehaltene Rücklagenvoraussetzung."
    unpaidOwnShares.findings,
  demo "open-payout" "Auszahlung in das erforderliche Vermögen bei unbekannten Ausnahmen; Einziehung ohne vertragliche Grundlage."
    openPayout.findings
]

end Examples

def package : Package :=
  ⟨"capital-maintenance", "Ergebnisverwendung, Kapitalerhaltung, Erstattung verbotener Rückzahlungen, eigene Geschäftsanteile und Einziehung nach §§ 29–34 GmbHG", Examples.cases⟩

end GermanLegalLean.GmbHG.CapitalMaintenance
