import GermanLegalLean.Statutes.BGB.AvoidanceGrounds
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.HGB.BalanceSheetLayout

open BGB (Branch Package PackageCase)
open BGB.AvoidanceGrounds (Moment)

/-! ### Quellen -/

abbrev pgHoldersSource := "hgb.264c.1.1.shareholder-items-separate-or-in-annex"
abbrev pgMarkSource := "hgb.264c.1.2.shareholder-items-marked-under-other-items"
abbrev pgEquitySource := "hgb.264c.2.1.equity-items-capital-shares-reserves-carryforward-result"
abbrev pgSharesSource := "hgb.264c.2.2.capital-shares-instead-of-subscribed-capital"
abbrev pgLossSource := "hgb.264c.2.3.loss-written-off-against-capital-share"
abbrev pgReceivableSource := "hgb.264c.2.4.excess-loss-as-payment-obligation-receivable"
abbrev pgUncoveredSource := "hgb.264c.2.5.excess-loss-without-obligation-as-uncovered-loss-share"
abbrev pgLimitedSource := "hgb.264c.2.6.limited-partners-same-treatment-shown-separately"
abbrev pgLimitedClaimSource := "hgb.264c.2.7.receivable-only-with-payment-obligation"
abbrev pgReservesSource := "hgb.264c.2.8.reserves-only-by-partnership-agreement"
abbrev pgLiabilitySumSource := "hgb.264c.2.9.registered-liability-sums-in-annex"
abbrev pgPrivateSource := "hgb.264c.3.1.private-assets-and-items-excluded"
abbrev pgPartnerTaxSource := "hgb.264c.3.2.partner-tax-shown-openly-after-result"
abbrev pgComplementarySource := "hgb.264c.4.1.shares-in-complementary-company-under-a-iii-1-or-3"
abbrev pgCounterItemSource := "hgb.264c.4.2.special-item-for-capitalised-own-shares"
abbrev pgAbridgedSource := "hgb.264c.5.1.abridged-balance-sheet-follows-election"
abbrev pgAmountsSource := "hgb.264c.5.2.determination-of-items-unaffected"

abbrev formSource := "hgb.265.1.1.form-of-presentation-retained"
abbrev formAnnexSource := "hgb.265.1.2.deviations-stated-and-reasoned-in-annex"
abbrev priorSource := "hgb.265.2.1.prior-year-amount-for-each-item"
abbrev incomparableSource := "hgb.265.2.2.incomparable-amounts-stated-and-explained"
abbrev adjustedSource := "hgb.265.2.3.adjusted-prior-year-amount-stated-and-explained"
abbrev multiSource := "hgb.265.3.1.belonging-to-several-items-noted"
abbrev branchSource := "hgb.265.4.1.several-branches-supplementary-layout"
abbrev branchAnnexSource := "hgb.265.4.2.supplement-stated-and-reasoned"
abbrev subdivisionSource := "hgb.265.5.1.further-subdivision-keeps-prescribed-layout"
abbrev newItemSource := "hgb.265.5.2.new-items-only-if-not-covered"
abbrev arabicSource := "hgb.265.6.1.arabic-items-changed-if-clarity-requires"
abbrev combineSource := "hgb.265.7.1.arabic-items-combined-if-immaterial-or-clearer"
abbrev combineImmaterialSource := "hgb.265.7.1.1.amount-immaterial"
abbrev combineClaritySource := "hgb.265.7.1.2.clarity-increased-and-shown-separately-in-annex"
abbrev emptySource := "hgb.265.8.1.empty-item-omitted-unless-prior-year-amount"

abbrev resultUseSource := "hgb.268.1.1.balance-sheet-after-use-of-result"
abbrev balanceProfitSource := "hgb.268.1.2.balance-profit-replaces-result-and-carryforward"
abbrev carrySource := "hgb.268.1.3.carryforward-stated-in-annex-or-balance-sheet"
abbrev deficitSource := "hgb.268.3.1.deficit-not-covered-by-equity-on-asset-side"
abbrev receivablesSource := "hgb.268.4.1.receivables-over-one-year-noted"
abbrev afterDateAssetsSource := "hgb.268.4.2.assets-arising-after-balance-date-explained"
abbrev liabilitiesSource := "hgb.268.5.1.liabilities-by-remaining-term-noted"
abbrev advancesSource := "hgb.268.5.2.advances-received-under-liabilities"
abbrev afterDateLiabilitiesSource := "hgb.268.5.3.liabilities-arising-after-balance-date-explained"
abbrev discountSource := "hgb.268.6.1.difference-in-prepaid-expenses-shown-or-stated"
abbrev contingentSource := "hgb.268.7.1.contingent-liabilities-in-annex"
abbrev contingentAnnexSource := "hgb.268.7.1.1.liabilities-and-contingencies-in-annex"
abbrev contingentSecuritySource := "hgb.268.7.1.2.contingencies-separately-with-security"
abbrev contingentPensionSource := "hgb.268.7.1.3.pension-and-affiliated-obligations-separately"
abbrev blockSource := "hgb.268.8.1.distribution-needs-reserves-covering-intangibles"
abbrev blockDeferredSource := "hgb.268.8.2.excess-of-deferred-tax-assets-included"
abbrev blockFairValueSource := "hgb.268.8.3.fair-value-excess-of-plan-assets-included"

abbrev capitalReserveSource := "hgb.270.1.1.capital-reserve-movements-at-preparation"
abbrev profitReserveSource := "hgb.270.2.1.profit-reserve-movements-at-preparation"

abbrev participationSource := "hgb.271.1.1.participation-lasting-connection-through-shares"
abbrev certificateSource := "hgb.271.1.2.certification-irrelevant"
abbrev presumptionSource := "hgb.271.1.3.presumed-above-one-fifth"
abbrev aktgSource := "hgb.271.1.4.calculation-under-aktg-16"
abbrev cooperativeSource := "hgb.271.1.5.cooperative-membership-not-participation"
abbrev affiliatedSource := "hgb.271.2.1.affiliated-parent-and-subsidiary"
abbrev siblingSource := "hgb.271.2.1.sister-companies-affiliated"

abbrev nominalSource := "hgb.272.1.1.subscribed-capital-at-nominal-amount"
abbrev notCalledSource := "hgb.272.1.2.uncalled-contributions-deducted-openly"
abbrev calledCapitalSource := "hgb.272.1.2.called-capital-in-main-column"
abbrev calledReceivableSource := "hgb.272.1.2.called-unpaid-amount-as-receivable"
abbrev ownDeductSource := "hgb.272.1a.1.own-shares-deducted-in-pre-column"
abbrev ownOffsetSource := "hgb.272.1a.2.difference-offset-against-free-reserves"
abbrev ancillarySource := "hgb.272.1a.3.ancillary-costs-are-expenses"
abbrev saleEndsSource := "hgb.272.1b.1.deduction-ends-after-sale"
abbrev saleReservesSource := "hgb.272.1b.2.excess-to-reserves-up-to-offset-amount"
abbrev saleCapitalSource := "hgb.272.1b.3.remaining-excess-to-capital-reserve"
abbrev saleCostsSource := "hgb.272.1b.4.sale-costs-are-expenses"
abbrev capitalReserveItemsSource := "hgb.272.2.1.capital-reserve-items"
abbrev premiumSource := "hgb.272.2.1.1.issue-premium"
abbrev optionSource := "hgb.272.2.1.2.conversion-and-option-rights"
abbrev preferenceSource := "hgb.272.2.1.3.payments-for-preference"
abbrev otherPaymentsSource := "hgb.272.2.1.4.other-payments-into-equity"
abbrev profitOriginSource := "hgb.272.3.1.profit-reserves-only-from-result"
abbrev profitKindsSource := "hgb.272.3.2.statutory-articles-and-other-profit-reserves"
abbrev parentReserveSource := "hgb.272.4.1.reserve-for-shares-in-parent"
abbrev parentAmountSource := "hgb.272.4.2.reserve-equals-carrying-amount"
abbrev parentFreeSource := "hgb.272.4.3.formed-from-free-reserves-at-preparation"
abbrev parentReleaseSource := "hgb.272.4.4.reserve-released-on-disposal-or-write-down"
abbrev participationReserveSource := "hgb.272.5.1.reserve-for-undistributed-participation-profit"
abbrev participationReleaseSource := "hgb.272.5.2.reserve-released-on-receipt-or-claim"

abbrev deferredPassiveSource := "hgb.274.1.1.deferred-tax-liabilities-recognised"
abbrev deferredActiveSource := "hgb.274.1.2.deferred-tax-assets-may-be-recognised"
abbrev deferredGrossSource := "hgb.274.1.3.recognition-without-netting"
abbrev lossCarrySource := "hgb.274.1.4.tax-loss-carryforwards-within-five-years"
abbrev rateSource := "hgb.274.2.1.individual-tax-rate-at-reversal-no-discounting"
abbrev releaseSource := "hgb.274.2.2.items-released-on-occurrence-or-lapse"
abbrev plSource := "hgb.274.2.3.change-shown-under-taxes-on-income"
abbrev minTaxSource := "hgb.274.3.1.minimum-tax-differences-disregarded"
abbrev minTaxDomesticSource := "hgb.274.3.1.1.minimum-tax-act"
abbrev minTaxForeignSource := "hgb.274.3.1.2.foreign-minimum-tax-act"

abbrev smallReliefSource := "hgb.274a.1.small-companies-exempt-from-the-following"
abbrev smallReceivablesSource := "hgb.274a.1.1.receivables-explanation-268-4-2"
abbrev smallLiabilitiesSource := "hgb.274a.1.2.liabilities-explanation-268-5-3"
abbrev smallDiscountSource := "hgb.274a.1.3.deferred-difference-268-6"
abbrev smallDeferredSource := "hgb.274a.1.4.deferred-taxes-274"

private def branch (subject : String) (t : Option Tick) (id : String) (sources : List String) (outcome : String)
    (g : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, g, if g.established then t else none⟩

/-- Gemeinsame Eingaben jeder Prüfung. -/
structure Ctx where
  name : String
  atTime : Moment
  pinnedVersionApplies : Evidence := .unknown
  /-- Die Gesellschaft ist eine Kapitalgesellschaft. -/
  capitalCompany : Evidence := .unknown
  deriving Repr

def Ctx.base (c : Ctx) (source : String) : Guard := .all [
  .check "Der Gegenstand der Prüfung ist bezeichnet" (!c.name.isEmpty),
  .fact "Der ausgewiesene HGB-Stand gilt für den geprüften Zeitpunkt" c.pinnedVersionApplies [source]]

def Ctx.scope (c : Ctx) (source : String) : Guard := .all [
  c.base source,
  .fact "Es handelt sich um eine Kapitalgesellschaft" c.capitalCompany [source]]

/-- Wie die Bilanz das Jahresergebnis berücksichtigt (§ 268 Absatz 1, § 270 Absatz 2). -/
inductive Use where
  | unused | partly | full
  deriving BEq, DecidableEq, Repr

/-! ### § 264c: Personenhandelsgesellschaften im Sinne des § 264a -/

inductive EquityItem where
  | capitalShares | reserves | carryforward | result | subscribedCapital | other
  deriving BEq, DecidableEq, Repr

inductive ComplementaryLine where
  | affiliated | participation | other
  deriving BEq, DecidableEq, Repr

/-- Ausleihung, Forderung oder Verbindlichkeit gegenüber Gesellschaftern. -/
structure Holder where
  name : String
  separate : Bool := false
  inAnnex : Bool := false
  underOtherItem : Bool := false
  marked : Bool := false
  deriving Repr

/-- Kapitalanteil eines persönlich haftenden Gesellschafters oder die Einlage der Kommanditisten; Beträge in Euro. -/
structure Partner where
  share : Nat := 0
  loss : Nat := 0
  shownShare : Nat := 0
  /-- Geleistete Einlage (nur Kommanditisten). -/
  paid : Nat := 0
  /-- Entnommene Gewinnanteile (nur Kommanditisten). -/
  withdrawal : Nat := 0
  shownReceivable : Nat := 0
  shownWithdrawalReceivable : Nat := 0
  shownUncovered : Nat := 0
  uncoveredLabelled : Bool := false
  uncoveredAtEnd : Bool := false
  /-- Es besteht eine Zahlungs- beziehungsweise Einzahlungsverpflichtung. -/
  obligation : Evidence := .unknown
  deriving Repr

/-- Der den Kapitalanteil übersteigende Verlust. -/
def Partner.excess (p : Partner) : Nat := p.loss - p.share

def Partner.remaining (p : Partner) : Nat := p.share - p.loss

/-- Höchstbetrag der Forderung wegen einer Entnahme, die den Kapitalanteil unter die geleistete Einlage mindert. -/
def Partner.withdrawalCap (p : Partner) : Nat :=
  if p.remaining < p.paid + p.withdrawal then min p.withdrawal (p.paid + p.withdrawal - p.remaining) else 0

def Partner.writtenOff (p : Partner) : Guard :=
  .check "Der auf den Kapitalanteil entfallende Verlust ist vom Kapitalanteil abgeschrieben" (p.shownShare == p.remaining)

def Partner.receivable (p : Partner) (src : String) : Guard := .any [
  .check "Der Verlust übersteigt den Kapitalanteil nicht" (p.excess == 0),
  .all [.fact "Es besteht eine Zahlungsverpflichtung" p.obligation [src],
        .check "Der übersteigende Verlust ist als „Einzahlungsverpflichtungen persönlich haftender Gesellschafter“ unter den Forderungen ausgewiesen"
          (p.shownReceivable == p.excess)],
  .all [.deny (.fact "Es besteht eine Zahlungsverpflichtung" p.obligation [src]),
        .check "Es ist keine Forderung ausgewiesen" (p.shownReceivable == 0)]]

def Partner.uncovered (p : Partner) (src : String) : Guard := .any [
  .check "Der Verlust übersteigt den Kapitalanteil nicht" (p.excess == 0),
  .all [.deny (.fact "Es besteht eine Zahlungsverpflichtung" p.obligation [src]),
        .check "Der übersteigende Betrag ist als nicht durch Vermögenseinlagen gedeckter Verlustanteil ausgewiesen" (p.shownUncovered == p.excess),
        .check "Der Posten trägt die Bezeichnung „Nicht durch Vermögenseinlagen gedeckter Verlustanteil persönlich haftender Gesellschafter“" p.uncoveredLabelled,
        .check "Der Posten steht gemäß § 268 Absatz 3 am Schluss der Aktivseite" p.uncoveredAtEnd],
  .all [.fact "Es besteht eine Zahlungsverpflichtung" p.obligation [src],
        .check "Es ist kein nicht gedeckter Verlustanteil ausgewiesen" (p.shownUncovered == 0)]]

def Partner.claimAllowed (p : Partner) (src : String) : Guard := .all [
  .any [.check "Es ist keine Forderung ausgewiesen" (p.shownReceivable == 0),
        .all [.fact "Es besteht eine Einzahlungsverpflichtung" p.obligation [src],
              .check "Die Forderung übersteigt den Verlustbetrag über dem Kapitalanteil nicht" (p.shownReceivable ≤ p.excess)]],
  .any [.check "Es ist keine Forderung aus Entnahmen ausgewiesen" (p.shownWithdrawalReceivable == 0),
        .all [.fact "Es besteht eine Einzahlungsverpflichtung" p.obligation [src],
              .check "Die Forderung übersteigt nicht den Betrag, um den die Entnahme den Kapitalanteil unter die geleistete Einlage mindert"
                (p.shownWithdrawalReceivable ≤ p.withdrawalCap)]]]

structure Pg extends Ctx where
  /-- Die Gesellschaft ist eine offene Handelsgesellschaft oder Kommanditgesellschaft im Sinne des § 264a Absatz 1. -/
  partnership : Evidence := .unknown
  holders : List Holder := []
  /-- Es liegt ein Ausnahmefall von der Regel des Absatzes 1 Satz 1 vor. -/
  holdersException : Evidence := .unknown
  equityItems : List EquityItem := []
  general : Partner := {}
  limited : Partner := {}
  limitedSeparate : Bool := false
  reservesShown : Nat := 0
  reservesByAgreement : Nat := 0
  registeredLiability : Nat := 0
  paidLiability : Nat := 0
  annexUnpaid : Nat := 0
  privateAssets : Nat := 0
  privateItems : Nat := 0
  partnerTaxShown : Bool := false
  partnerTaxAfterResult : Bool := false
  partnerTaxOpen : Bool := false
  partnerTaxAmount : Nat := 0
  annualResult : Nat := 0
  /-- Steuersatz der Komplementärgesellschaft in Promille. -/
  complementaryRate : Nat := 0
  complementaryLine : ComplementaryLine := .other
  capitalisedShares : Nat := 0
  counterItem : Nat := 0
  counterItemAfterEquity : Bool := false
  counterItemLabelled : Bool := false
  abridged : Evidence := .unknown
  abridgedFollowsElection : Bool := false
  equityAbridged : Nat := 0
  equityByParagraphs : Nat := 0
  deriving Repr

def Pg.scope (a : Pg) (src : String) : Guard := .all [
  a.base src,
  .fact "Es handelt sich um eine offene Handelsgesellschaft oder Kommanditgesellschaft im Sinne des § 264a Absatz 1" a.partnership [src]]

def Pg.unpaidLiability (a : Pg) : Nat := a.registeredLiability - a.paidLiability

def Pg.partnerTax (a : Pg) : Nat := a.annualResult * a.complementaryRate / 1000

def Pg.holdersSeparate (a : Pg) : Guard := .all [
  a.scope pgHoldersSource,
  .any [.fact "Es liegt ein Ausnahmefall von der Regel vor" a.holdersException [pgHoldersSource],
        .check "Jede Ausleihung, Forderung und Verbindlichkeit gegenüber Gesellschaftern ist gesondert ausgewiesen oder im Anhang angegeben"
          (a.holders.all fun h => h.separate || h.inAnnex)]]

def Pg.holdersMarked (a : Pg) : Guard := .all [
  a.scope pgMarkSource,
  .check "Wo sie unter anderen Posten stehen, ist die Eigenschaft als Gesellschafterposten vermerkt"
    (a.holders.all fun h => !h.underOtherItem || h.marked)]

def Pg.equityRule (a : Pg) : Guard := .all [
  a.scope pgEquitySource,
  .check "Als Eigenkapital sind Kapitalanteile, Rücklagen, Gewinn- oder Verlustvortrag und Jahresüberschuss oder Jahresfehlbetrag gesondert ausgewiesen"
    (a.equityItems == [.capitalShares, .reserves, .carryforward, .result])]

def Pg.sharesRule (a : Pg) : Guard := .all [
  a.scope pgSharesSource,
  .check "Anstelle des gezeichneten Kapitals sind die Kapitalanteile der persönlich haftenden Gesellschafter ausgewiesen"
    (a.equityItems.contains .capitalShares && !a.equityItems.contains .subscribedCapital)]

def Pg.lossRule (a : Pg) : Guard := .all [a.scope pgLossSource, a.general.writtenOff]

def Pg.receivableRule (a : Pg) : Guard := .all [a.scope pgReceivableSource, a.general.receivable pgReceivableSource]

def Pg.uncoveredRule (a : Pg) : Guard := .all [a.scope pgUncoveredSource, a.general.uncovered pgUncoveredSource]

def Pg.limitedRule (a : Pg) : Guard := .all [
  a.scope pgLimitedSource,
  .check "Die Einlagen der Kommanditisten sind insgesamt gesondert gegenüber den Kapitalanteilen der persönlich haftenden Gesellschafter ausgewiesen" a.limitedSeparate,
  a.limited.writtenOff, a.limited.receivable pgLimitedSource, a.limited.uncovered pgLimitedSource]

def Pg.limitedClaim (a : Pg) : Guard := .all [a.scope pgLimitedClaimSource, a.limited.claimAllowed pgLimitedClaimSource]

def Pg.reservesRule (a : Pg) : Guard := .all [
  a.scope pgReservesSource,
  .check "Als Rücklagen sind nur Beträge ausgewiesen, die auf Grund einer gesellschaftsrechtlichen Vereinbarung gebildet worden sind"
    (a.reservesShown ≤ a.reservesByAgreement)]

def Pg.liabilitySums (a : Pg) : Guard := .all [
  a.scope pgLiabilitySumSource,
  .check "Im Anhang ist der nicht geleistete Teil der eingetragenen Haftsummen angegeben" (a.annexUnpaid == a.unpaidLiability)]

def Pg.privateRule (a : Pg) : Guard := .all [
  a.scope pgPrivateSource,
  .check "Privatvermögen der Gesellschafter steht nicht in der Bilanz" (a.privateAssets == 0),
  .check "Aufwendungen und Erträge aus dem Privatvermögen stehen nicht in der Gewinn- und Verlustrechnung" (a.privateItems == 0)]

def Pg.partnerTaxRule (a : Pg) : Guard := .all [
  a.scope pgPartnerTaxSource,
  .any [.check "Ein Steueraufwand der Gesellschafter ist nicht ausgewiesen" (!a.partnerTaxShown),
        .all [.check "Der Steueraufwand folgt dem Posten Jahresüberschuss oder Jahresfehlbetrag" a.partnerTaxAfterResult,
              .check "Der Steueraufwand ist offen abgesetzt oder hinzugerechnet" a.partnerTaxOpen,
              .check "Der Steueraufwand entspricht dem Steuersatz der Komplementärgesellschaft" (a.partnerTaxAmount == a.partnerTax)]]]

def Pg.complementaryRule (a : Pg) : Guard := .all [
  a.scope pgComplementarySource,
  .check "Die Anteile an der Komplementärgesellschaft stehen unter A.III.1 oder A.III.3"
    (a.complementaryLine == .affiliated || a.complementaryLine == .participation)]

def Pg.counterItemRule (a : Pg) : Guard := .all [
  a.scope pgCounterItemSource,
  .check "Der Sonderposten „Ausgleichsposten für aktivierte eigene Anteile“ entspricht dem aktivierten Betrag" (a.counterItem == a.capitalisedShares),
  .check "Der Sonderposten steht nach dem Posten Eigenkapital" (a.capitalisedShares == 0 || a.counterItemAfterEquity),
  .check "Der Sonderposten trägt die vorgeschriebene Bezeichnung" (a.capitalisedShares == 0 || a.counterItemLabelled)]

def Pg.abridgedRule (a : Pg) : Guard := .all [
  a.scope pgAbridgedSource,
  .any [.deny (.fact "Die Gesellschaft macht von einem Wahlrecht nach § 266 Absatz 1 Satz 3 oder 4 Gebrauch" a.abridged [pgAbridgedSource]),
        .check "Die Gliederung der verkürzten Bilanz richtet sich nach der Ausübung des Wahlrechts" a.abridgedFollowsElection]]

def Pg.amountsRule (a : Pg) : Guard := .all [
  a.scope pgAmountsSource,
  .check "Die Ermittlung der Bilanzposten nach den Absätzen 1 bis 4 ist von der verkürzten Gliederung unberührt" (a.equityAbridged == a.equityByParagraphs)]

def Pg.findings (a : Pg) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "holders" [pgHoldersSource] "Ausleihungen, Forderungen und Verbindlichkeiten gegenüber Gesellschaftern sind gesondert ausgewiesen oder im Anhang angegeben" a.holdersSeparate,
   b "holders-marked" [pgMarkSource] "Der Gesellschafterbezug ist bei Ausweis unter anderen Posten vermerkt" a.holdersMarked,
   b "equity" [pgEquitySource] "Das Eigenkapital ist in die vier Posten der Personenhandelsgesellschaft gegliedert" a.equityRule,
   b "shares" [pgSharesSource] "Kapitalanteile stehen anstelle des gezeichneten Kapitals" a.sharesRule,
   b "loss" [pgLossSource] "Der Verlustanteil ist vom Kapitalanteil abgeschrieben" a.lossRule,
   b "receivable" [pgReceivableSource] "Der übersteigende Verlust ist bei Zahlungsverpflichtung als Forderung ausgewiesen" a.receivableRule,
   b "uncovered" [pgUncoveredSource] "Der übersteigende Verlust ist ohne Zahlungsverpflichtung als nicht gedeckter Verlustanteil ausgewiesen" a.uncoveredRule,
   b "limited" [pgLimitedSource] "Die Einlagen der Kommanditisten sind entsprechend und gesondert behandelt" a.limitedRule,
   b "limited-claim" [pgLimitedClaimSource] "Forderungen gegen Kommanditisten sind nur bei Einzahlungsverpflichtung ausgewiesen" a.limitedClaim,
   b "reserves" [pgReservesSource] "Rücklagen beruhen auf einer gesellschaftsrechtlichen Vereinbarung" a.reservesRule,
   b "liability-sums" [pgLiabilitySumSource] "Die nicht geleisteten Haftsummen sind im Anhang angegeben" a.liabilitySums,
   b "private" [pgPrivateSource] "Privatvermögen und private Aufwendungen und Erträge sind ausgeschlossen" a.privateRule,
   b "partner-tax" [pgPartnerTaxSource] "Ein Steueraufwand der Gesellschafter steht nur offen nach dem Jahresergebnis in Höhe des Steuersatzes der Komplementärgesellschaft" a.partnerTaxRule,
   b "complementary" [pgComplementarySource] "Anteile an Komplementärgesellschaften stehen unter A.III.1 oder A.III.3" a.complementaryRule,
   b "counter-item" [pgCounterItemSource] "Der Ausgleichsposten für aktivierte eigene Anteile ist gebildet" a.counterItemRule,
   b "abridged" [pgAbridgedSource] "Die verkürzte Bilanz folgt der Ausübung des Wahlrechts" a.abridgedRule,
   b "amounts" [pgAmountsSource] "Die Ermittlung der Bilanzposten bleibt unberührt" a.amountsRule]

/-! ### § 265: Allgemeine Gliederungsgrundsätze -/

/-- Ein Posten der Bilanz oder der Gewinn- und Verlustrechnung; Beträge in Euro. -/
structure Line where
  name : String
  current : Nat := 0
  prior : Nat := 0
  shown : Bool := true
  priorShown : Bool := true
  deriving Repr

structure General extends Ctx where
  formChanged : Bool := false
  specialCircumstances : Evidence := .unknown
  annexStatesDeviation : Bool := false
  annexReasonsDeviation : Bool := false
  lines : List Line := []
  incomparable : Evidence := .unknown
  annexNotesIncomparable : Bool := false
  annexExplainsIncomparable : Bool := false
  priorAdjusted : Evidence := .unknown
  annexNotesAdjustment : Bool := false
  annexExplainsAdjustment : Bool := false
  /-- Ein Vermögensgegenstand oder eine Schuld fällt unter mehrere Posten. -/
  multipleItems : Evidence := .unknown
  /-- Der Vermerk ist für einen klaren und übersichtlichen Abschluss erforderlich. -/
  clarityRequiresNote : Evidence := .unknown
  noteAtItem : Bool := false
  noteInAnnex : Bool := false
  /-- Zahl der Gliederungsvorschriften, die die Geschäftszweige verlangen. -/
  branchLayouts : Nat := 1
  mainLayoutApplied : Bool := false
  supplementedLayouts : Nat := 0
  supplementInAnnex : Bool := false
  supplementReasoned : Bool := false
  subdivided : Bool := false
  prescribedKept : Bool := true
  newItems : Bool := false
  coveredByPrescribed : Evidence := .unknown
  particularitiesRequireChange : Evidence := .unknown
  arabicChanged : Bool := false
  otherItemsChanged : Bool := false
  combined : Bool := false
  formblattPrescribed : Evidence := .unknown
  immaterial : Evidence := .unknown
  clarityGain : Evidence := .unknown
  annexSeparate : Bool := false
  deriving Repr

def General.formRule (a : General) : Guard := .all [
  a.base formSource,
  .any [.check "Die Form der Darstellung ist beibehalten" (!a.formChanged),
        .fact "Wegen besonderer Umstände ist eine Abweichung erforderlich" a.specialCircumstances [formSource]]]

def General.formAnnex (a : General) : Guard := .all [
  a.base formAnnexSource,
  .any [.check "Die Form der Darstellung ist beibehalten" (!a.formChanged),
        .all [.check "Die Abweichung ist im Anhang angegeben" a.annexStatesDeviation,
              .check "Die Abweichung ist im Anhang begründet" a.annexReasonsDeviation]]]

def General.priorRule (a : General) : Guard := .all [
  a.base priorSource,
  .check "Zu jedem ausgewiesenen Posten ist der Betrag des Vorjahres angegeben" (a.lines.all fun l => !l.shown || l.priorShown)]

def General.incomparableRule (a : General) : Guard := .all [
  a.base incomparableSource,
  .any [.deny (.fact "Die Beträge sind nicht vergleichbar" a.incomparable [incomparableSource]),
        .all [.check "Die fehlende Vergleichbarkeit ist im Anhang angegeben" a.annexNotesIncomparable,
              .check "Die fehlende Vergleichbarkeit ist im Anhang erläutert" a.annexExplainsIncomparable]]]

def General.adjustedRule (a : General) : Guard := .all [
  a.base adjustedSource,
  .any [.deny (.fact "Der Vorjahresbetrag ist angepasst worden" a.priorAdjusted [adjustedSource]),
        .all [.check "Die Anpassung ist im Anhang angegeben" a.annexNotesAdjustment,
              .check "Die Anpassung ist im Anhang erläutert" a.annexExplainsAdjustment]]]

def General.multiRule (a : General) : Guard := .all [
  a.base multiSource,
  .any [.deny (.fact "Der Gegenstand oder die Schuld fällt unter mehrere Posten" a.multipleItems [multiSource]),
        .deny (.fact "Der Vermerk ist für einen klaren und übersichtlichen Abschluss erforderlich" a.clarityRequiresNote [multiSource]),
        .check "Die Mitzugehörigkeit ist beim ausweisenden Posten vermerkt" a.noteAtItem,
        .check "Die Mitzugehörigkeit ist im Anhang angegeben" a.noteInAnnex]]

def General.branchRule (a : General) : Guard := .all [
  a.base branchSource,
  .any [.check "Es gilt nur eine Gliederungsvorschrift" (a.branchLayouts ≤ 1),
        .all [.check "Der Jahresabschluss ist nach der Gliederung eines Geschäftszweigs aufgestellt" a.mainLayoutApplied,
              .check "Er ist nach den Gliederungsvorschriften aller übrigen Geschäftszweige ergänzt" (a.supplementedLayouts + 1 == a.branchLayouts)]]]

def General.branchAnnex (a : General) : Guard := .all [
  a.base branchAnnexSource,
  .any [.check "Es gilt nur eine Gliederungsvorschrift" (a.branchLayouts ≤ 1),
        .all [.check "Die Ergänzung ist im Anhang angegeben" a.supplementInAnnex,
              .check "Die Ergänzung ist im Anhang begründet" a.supplementReasoned]]]

def General.subdivision (a : General) : Guard := .all [
  a.base subdivisionSource,
  .any [.check "Die Posten sind nicht weiter untergliedert" (!a.subdivided),
        .check "Die vorgeschriebene Gliederung ist beachtet" a.prescribedKept]]

def General.newItem (a : General) : Guard := .all [
  a.base newItemSource,
  .any [.check "Es sind keine neuen Posten oder Zwischensummen hinzugefügt" (!a.newItems),
        .deny (.fact "Der Inhalt wird von einem vorgeschriebenen Posten gedeckt" a.coveredByPrescribed [newItemSource])]]

def General.arabicRule (a : General) : Guard := .all [
  a.base arabicSource,
  .any [.deny (.fact "Besonderheiten der Kapitalgesellschaft verlangen eine Änderung für einen klaren und übersichtlichen Abschluss" a.particularitiesRequireChange [arabicSource]),
        .check "Gliederung und Bezeichnung der arabisch nummerierten Posten sind geändert" a.arabicChanged],
  .check "Andere als arabisch nummerierte Posten sind nicht geändert" (!a.otherItemsChanged)]

def General.combineRule (a : General) : Guard := .all [
  a.base combineSource,
  .any [.check "Es sind keine Posten zusammengefasst" (!a.combined),
        .all [.deny (.fact "Besondere Formblätter sind vorgeschrieben" a.formblattPrescribed [combineSource]),
              .any [.fact "Der Betrag ist für das Bild der Lage nicht erheblich" a.immaterial [combineSource],
                    .all [.fact "Die Klarheit der Darstellung wird vergrößert" a.clarityGain [combineSource],
                          .check "Die zusammengefassten Posten sind im Anhang gesondert ausgewiesen" a.annexSeparate]]]]]

def General.immaterialRule (a : General) : Guard := .all [
  a.base combineImmaterialSource,
  .fact "Der Betrag ist für das Bild der Lage nicht erheblich" a.immaterial [combineImmaterialSource]]

def General.clarityRule (a : General) : Guard := .all [
  a.base combineClaritySource,
  .fact "Die Klarheit der Darstellung wird vergrößert" a.clarityGain [combineClaritySource],
  .check "Die zusammengefassten Posten sind im Anhang gesondert ausgewiesen" a.annexSeparate]

def General.emptyRule (a : General) : Guard := .all [
  a.base emptySource,
  .check "Nicht aufgeführte Posten weisen weder im Geschäftsjahr noch im Vorjahr einen Betrag aus"
    (a.lines.all fun l => l.shown || (l.current == 0 && l.prior == 0))]

def General.findings (a : General) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "form" [formSource] "Die Form der Darstellung ist beibehalten oder die Abweichung hat einen besonderen Umstand" a.formRule,
   b "form-annex" [formAnnexSource] "Abweichungen sind im Anhang angegeben und begründet" a.formAnnex,
   b "prior" [priorSource] "Zu jedem Posten steht der Vorjahresbetrag" a.priorRule,
   b "incomparable" [incomparableSource] "Fehlende Vergleichbarkeit ist im Anhang angegeben und erläutert" a.incomparableRule,
   b "adjusted" [adjustedSource] "Die Anpassung des Vorjahresbetrags ist im Anhang angegeben und erläutert" a.adjustedRule,
   b "multi" [multiSource] "Die Mitzugehörigkeit zu anderen Posten ist vermerkt oder im Anhang angegeben" a.multiRule,
   b "branches" [branchSource] "Bei mehreren Geschäftszweigen ist die Gliederung ergänzt" a.branchRule,
   b "branches-annex" [branchAnnexSource] "Die Ergänzung ist im Anhang angegeben und begründet" a.branchAnnex,
   b "subdivision" [subdivisionSource] "Weitere Untergliederung wahrt die vorgeschriebene Gliederung" a.subdivision,
   b "new-items" [newItemSource] "Neue Posten füllen keinen vorgeschriebenen Posten aus" a.newItem,
   b "arabic" [arabicSource] "Arabisch nummerierte Posten sind bei Besonderheiten geändert" a.arabicRule,
   b "combine" [combineSource] "Zusammenfassung arabisch nummerierter Posten ist zulässig" a.combineRule,
   b "combine-immaterial" [combineImmaterialSource] "Der zusammengefasste Betrag ist nicht erheblich" a.immaterialRule,
   b "combine-clarity" [combineClaritySource] "Die Zusammenfassung vergrößert die Klarheit und ist im Anhang aufgeschlüsselt" a.clarityRule,
   b "empty" [emptySource] "Leerposten sind nur ohne Vorjahresbetrag weggelassen" a.emptyRule]

/-! ### § 268: Vorschriften zu einzelnen Posten -/

structure Receivable where
  name : String
  over1y : Nat := 0
  noted : Option Nat := none
  deriving Repr

structure Liability where
  name : String
  upTo1y : Nat := 0
  over1y : Nat := 0
  notedUpTo : Option Nat := none
  notedOver : Option Nat := none
  deriving Repr

structure Contingent where
  name : String
  inAnnex : Bool := true
  separate : Bool := true
  hasSecurities : Bool := false
  securitiesStated : Bool := false
  pension : Bool := false
  affiliated : Bool := false
  notedSeparately : Bool := false
  deriving Repr

structure Items extends Ctx where
  /-- Die Gesellschaft ist eine kleine Kapitalgesellschaft im Sinne des § 267 Absatz 1. -/
  small : Evidence := .unknown
  use : Use := .unused
  result : Int := 0
  carry : Int := 0
  withdrawals : Nat := 0
  transfers : Nat := 0
  distribution : Nat := 0
  balanceProfit : Int := 0
  showsBalanceProfit : Bool := false
  showsResultAndCarry : Bool := true
  carryInBalance : Bool := false
  carryInAnnex : Bool := false
  assets : Nat := 0
  liabilitiesWithoutEquity : Nat := 0
  equityLeft : Nat := 0
  shownDeficit : Nat := 0
  deficitLast : Bool := false
  deficitLabelled : Bool := false
  receivables : List Receivable := []
  afterDateAssets : Nat := 0
  afterDateAssetsLarge : Evidence := .unknown
  afterDateAssetsExplained : Bool := false
  liabilities : List Liability := []
  advancesReceived : Nat := 0
  advancesDeducted : Nat := 0
  advancesDeductedOpenly : Bool := false
  advancesShown : Nat := 0
  afterDateLiabilities : Nat := 0
  afterDateLiabilitiesLarge : Evidence := .unknown
  afterDateLiabilitiesExplained : Bool := false
  /-- Nach § 250 Absatz 3 aktivierter Unterschiedsbetrag. -/
  discount : Nat := 0
  discountStated : Nat := 0
  discountSeparate : Bool := false
  discountInAnnex : Bool := false
  contingents : List Contingent := []
  deriving Repr

def Items.profitAfterUse (a : Items) : Int := a.result + a.carry + (a.withdrawals : Int) - (a.transfers : Int)

/-- Ein Überschuss der Passivposten über die Aktivposten bei aufgebrauchtem Eigenkapital. -/
def Items.deficit (a : Items) : Nat :=
  if a.equityLeft == 0 && a.assets < a.liabilitiesWithoutEquity then a.liabilitiesWithoutEquity - a.assets else 0

def Items.relief (a : Items) (src : String) : Guard :=
  .fact "Die Gesellschaft ist eine kleine Kapitalgesellschaft und von der Erläuterungspflicht befreit (§ 274a)" a.small [src]

def Items.resultUse (a : Items) : Guard := .all [
  a.scope resultUseSource,
  .check "Die Bilanz berücksichtigt die Verwendung des Jahresergebnisses" (a.use != .unused),
  .check "Bei vollständiger Verwendung ist das Ergebnis samt Vortrag nach Rücklagenbewegung und Ausschüttung aufgebraucht"
    (a.use != .full || a.profitAfterUse == (a.distribution : Int))]

def Items.balanceProfitRule (a : Items) : Guard := .all [
  a.scope balanceProfitSource,
  .check "Die Bilanz ist unter Berücksichtigung der teilweisen Verwendung aufgestellt" (a.use == .partly),
  .check "Der Bilanzgewinn oder Bilanzverlust tritt an die Stelle der Posten Jahresergebnis und Ergebnisvortrag"
    (a.showsBalanceProfit && !a.showsResultAndCarry),
  .check "Der Posten umfasst Jahresergebnis, Vortrag, Entnahmen und Einstellungen" (a.balanceProfit == a.profitAfterUse),
  .check "Ein vorhandener Vortrag ist in der Bilanz gesondert angegeben" (a.carry == 0 || a.carryInBalance)]

def Items.carryRule (a : Items) : Guard := .all [
  a.scope carrySource,
  .check "Die Bilanz ist unter Berücksichtigung der teilweisen Verwendung aufgestellt" (a.use == .partly),
  .check "Ein vorhandener Vortrag ist in der Bilanz oder im Anhang angegeben" (a.carry == 0 || a.carryInBalance || a.carryInAnnex)]

def Items.deficitRule (a : Items) : Guard := .all [
  a.scope deficitSource,
  .check "Der Fehlbetrag entspricht dem Überschuss der Passivposten über die Aktivposten" (a.shownDeficit == a.deficit),
  .any [.check "Das Eigenkapital ist nicht durch Verluste aufgebraucht" (a.deficit == 0),
        .all [.check "Der Betrag steht am Schluss der Aktivseite" a.deficitLast,
              .check "Der Betrag trägt die Bezeichnung „Nicht durch Eigenkapital gedeckter Fehlbetrag“" a.deficitLabelled]]]

def Items.receivablesRule (a : Items) : Guard := .all [
  a.scope receivablesSource,
  .check "Bei jedem Posten ist der Betrag mit Restlaufzeit über einem Jahr vermerkt"
    (a.receivables.all fun r => r.over1y == 0 || r.noted == some r.over1y)]

def Items.afterDateAssetsRule (a : Items) : Guard := .all [
  a.scope afterDateAssetsSource,
  .any [a.relief afterDateAssetsSource,
        .check "Unter den sonstigen Vermögensgegenständen stehen keine erst nach dem Stichtag entstehenden Beträge" (a.afterDateAssets == 0),
        .deny (.fact "Die Beträge haben einen größeren Umfang" a.afterDateAssetsLarge [afterDateAssetsSource]),
        .check "Die Beträge sind im Anhang erläutert" a.afterDateAssetsExplained]]

def Items.liabilitiesRule (a : Items) : Guard := .all [
  a.scope liabilitiesSource,
  .check "Bei jedem Posten sind die Beträge mit Restlaufzeit bis zu einem Jahr und über einem Jahr vermerkt"
    (a.liabilities.all fun l => l.notedUpTo == some l.upTo1y && l.notedOver == some l.over1y)]

def Items.advancesRule (a : Items) : Guard := .all [
  a.scope advancesSource,
  .check "Offen abgesetzt sind höchstens die erhaltenen Anzahlungen" (a.advancesDeducted ≤ a.advancesReceived),
  .check "Das Absetzen von dem Posten Vorräte erfolgt offen" (a.advancesDeducted == 0 || a.advancesDeductedOpenly),
  .check "Der nicht abgesetzte Rest steht gesondert unter den Verbindlichkeiten" (a.advancesShown == a.advancesReceived - a.advancesDeducted)]

def Items.afterDateLiabilitiesRule (a : Items) : Guard := .all [
  a.scope afterDateLiabilitiesSource,
  .any [a.relief afterDateLiabilitiesSource,
        .check "Unter den Verbindlichkeiten stehen keine erst nach dem Stichtag entstehenden Beträge" (a.afterDateLiabilities == 0),
        .deny (.fact "Die Beträge haben einen größeren Umfang" a.afterDateLiabilitiesLarge [afterDateLiabilitiesSource]),
        .check "Die Beträge sind im Anhang erläutert" a.afterDateLiabilitiesExplained]]

def Items.discountRule (a : Items) : Guard := .all [
  a.scope discountSource,
  .any [a.relief discountSource,
        .check "Es ist kein Unterschiedsbetrag nach § 250 Absatz 3 aktiviert" (a.discount == 0),
        .all [.check "Der angegebene Betrag entspricht dem Unterschiedsbetrag" (a.discountStated == a.discount),
              .check "Der Unterschiedsbetrag ist in der Bilanz gesondert ausgewiesen oder im Anhang angegeben" (a.discountSeparate || a.discountInAnnex)]]]

def Items.contingentAnnex (a : Items) : Guard := .all [
  a.scope contingentAnnexSource,
  .check "Verbindlichkeiten und Haftungsverhältnisse, die nicht auf der Passivseite stehen, sind im Anhang angegeben"
    (a.contingents.all (·.inAnnex))]

def Items.contingentSecurity (a : Items) : Guard := .all [
  a.scope contingentSecuritySource,
  .check "Jedes Haftungsverhältnis ist gesondert unter Angabe der gewährten Pfandrechte und Sicherheiten angegeben"
    (a.contingents.all fun c => c.separate && (!c.hasSecurities || c.securitiesStated))]

def Items.contingentPension (a : Items) : Guard := .all [
  a.scope contingentPensionSource,
  .check "Verpflichtungen zur Altersversorgung und gegenüber verbundenen oder assoziierten Unternehmen sind jeweils gesondert vermerkt"
    (a.contingents.all fun c => !(c.pension || c.affiliated) || c.notedSeparately)]

def Items.contingentRule (a : Items) : Guard := .all [
  a.scope contingentSource,
  a.contingentAnnex, a.contingentSecurity, a.contingentPension]

def Items.findings (a : Items) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "result-use" [resultUseSource] "Die Bilanz darf unter Berücksichtigung der Ergebnisverwendung aufgestellt sein" a.resultUse,
   b "balance-profit" [balanceProfitSource] "Der Bilanzgewinn tritt an die Stelle der Posten Jahresergebnis und Vortrag" a.balanceProfitRule,
   b "carry" [carrySource] "Der Vortrag ist in der Bilanz oder im Anhang angegeben" a.carryRule,
   b "deficit" [deficitSource] "Ein nicht durch Eigenkapital gedeckter Fehlbetrag ist auf der Aktivseite ausgewiesen" a.deficitRule,
   b "receivables" [receivablesSource] "Forderungen mit Restlaufzeit über einem Jahr sind vermerkt" a.receivablesRule,
   b "assets-after-date" [afterDateAssetsSource] "Erst nach dem Stichtag entstehende Vermögensgegenstände sind erläutert" a.afterDateAssetsRule,
   b "liabilities" [liabilitiesSource] "Verbindlichkeiten sind nach Restlaufzeit vermerkt" a.liabilitiesRule,
   b "advances" [advancesSource] "Erhaltene Anzahlungen sind offen abgesetzt oder gesondert unter den Verbindlichkeiten ausgewiesen" a.advancesRule,
   b "liabilities-after-date" [afterDateLiabilitiesSource] "Erst nach dem Stichtag entstehende Verbindlichkeiten sind erläutert" a.afterDateLiabilitiesRule,
   b "discount" [discountSource] "Der Unterschiedsbetrag im Rechnungsabgrenzungsposten ist ausgewiesen oder angegeben" a.discountRule,
   b "contingent" [contingentSource] "Die Haftungsverhältnisse sind vollständig angegeben" a.contingentRule,
   b "contingent-annex" [contingentAnnexSource] "Haftungsverhältnisse stehen im Anhang" a.contingentAnnex,
   b "contingent-security" [contingentSecuritySource] "Haftungsverhältnisse sind gesondert mit Sicherheiten angegeben" a.contingentSecurity,
   b "contingent-pension" [contingentPensionSource] "Altersversorgungs- und Konzernverpflichtungen sind gesondert vermerkt" a.contingentPension]

/-! #### § 268 Absatz 8: Ausschüttungssperre -/

structure Payout extends Ctx where
  intangibles : Nat := 0
  deferredLiabilitiesIntangibles : Nat := 0
  deferredAssets : Nat := 0
  deferredLiabilities : Nat := 0
  fairValue : Nat := 0
  cost : Nat := 0
  deferredLiabilitiesFairValue : Nat := 0
  /-- Nach der Ausschüttung verbleibende frei verfügbare Rücklagen. -/
  freeReserves : Int := 0
  profitCarry : Nat := 0
  lossCarry : Nat := 0
  distribution : Nat := 0
  deriving Repr

def Payout.blocked1 (a : Payout) : Nat := a.intangibles - a.deferredLiabilitiesIntangibles
def Payout.blocked2 (a : Payout) : Nat := a.deferredAssets - a.deferredLiabilities
def Payout.blocked3 (a : Payout) : Nat := (a.fairValue - a.cost) - a.deferredLiabilitiesFairValue

/-- Frei verfügbare Rücklagen zuzüglich Gewinnvortrag und abzüglich Verlustvortrag. -/
def Payout.available (a : Payout) : Int := a.freeReserves + (a.profitCarry : Int) - (a.lossCarry : Int)

def Payout.noDistribution (a : Payout) : Guard := .check "Es wird kein Gewinn ausgeschüttet" (a.distribution == 0)

def Payout.block (a : Payout) : Guard := .all [
  a.scope blockSource,
  .any [a.noDistribution,
        .check "Rücklagen, Gewinnvortrag und Verlustvortrag decken die selbst geschaffenen immateriellen Vermögensgegenstände abzüglich der passiven latenten Steuern"
          ((a.blocked1 : Int) ≤ a.available)]]

def Payout.blockDeferred (a : Payout) : Guard := .all [
  a.scope blockDeferredSource,
  .any [a.noDistribution,
        .check "Die aktiven latenten Steuern übersteigen die passiven nicht und die Rücklagen decken auch den Mehrbetrag"
          ((a.blocked1 + a.blocked2 : Nat) ≤ a.available)]]

def Payout.blockFairValue (a : Payout) : Guard := .all [
  a.scope blockFairValueSource,
  .any [a.noDistribution,
        .check "Die Rücklagen decken auch den Betrag, um den der beizulegende Zeitwert die Anschaffungskosten übersteigt, abzüglich der passiven latenten Steuern"
          ((a.blocked1 + a.blocked2 + a.blocked3 : Nat) ≤ a.available)]]

def Payout.findings (a : Payout) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "block" [blockSource] "Die Ausschüttung wahrt die Sperre für selbst geschaffene immaterielle Vermögensgegenstände" a.block,
   b "block-deferred" [blockDeferredSource] "Die Ausschüttung wahrt die Sperre auch für den Überhang aktiver latenter Steuern" a.blockDeferred,
   b "block-fair-value" [blockFairValueSource] "Die Ausschüttung wahrt die Sperre auch für den Zeitwertüberhang des Deckungsvermögens" a.blockFairValue]

/-! ### §§ 271 und 272: Beteiligungen, verbundene Unternehmen und Eigenkapital -/

/-- Mutter- und Tochterunternehmen nach § 271 Absatz 2. -/
structure Group where
  /-- Die erste Gesellschaft ist Mutterunternehmen der zweiten nach § 290 Absatz 1 Satz 1 und Absatz 2 bis 4. -/
  controlsB : Evidence := .unknown
  controlsC : Evidence := .unknown
  legalFormB : String := ""
  seatB : String := ""
  deriving Repr

def Group.parentChild (g : Group) : Bool := g.controlsB == .yes

def Group.siblings (g : Group) : Bool := g.controlsB == .yes && g.controlsC == .yes

structure Part extends Ctx where
  sharesInOther : Evidence := .unknown
  lastingConnection : Evidence := .unknown
  certificated : Bool := false
  ownShares : Nat := 0
  dependentShares : Nat := 0
  accountShares : Nat := 0
  nominalCapital : Option Nat := none
  sumOfCapitalShares : Nat := 0
  targetOwnShares : Nat := 0
  claimedHeld : Nat := 0
  claimedBase : Nat := 0
  purposeRefuted : Evidence := .unknown
  cooperative : Evidence := .unknown
  group : Group := {}
  deriving Repr

/-- Die gesamten, nach § 16 Absatz 4 des Aktiengesetzes zugerechneten Anteile. -/
def Part.held (a : Part) : Nat := a.ownShares + a.dependentShares + a.accountShares

/-- Nennkapital oder Summe aller Kapitalanteile, abzüglich eigener Anteile des Unternehmens (§ 16 Absatz 2 des Aktiengesetzes). -/
def Part.base (a : Part) : Nat := a.nominalCapital.getD a.sumOfCapitalShares - a.targetOwnShares

def Part.presumed (a : Part) : Bool := a.base < 5 * a.held

def Part.classified (a : Part) : Bool :=
  a.cooperative != .yes &&
    ((a.sharesInOther == .yes && a.lastingConnection == .yes) || (a.presumed && a.purposeRefuted != .yes))

def Part.participationRule (a : Part) : Guard := .all [
  a.scope participationSource,
  .fact "Die Anteile bestehen an anderen Unternehmen" a.sharesInOther [participationSource],
  .fact "Die Anteile sind bestimmt, dem eigenen Geschäftsbetrieb durch dauernde Verbindung zu dienen" a.lastingConnection [participationSource]]

def Part.certificateRule (a : Part) : Guard := .all [
  a.scope certificateSource,
  .check "Die Anteile sind eine Beteiligung" a.classified,
  .check "Die Einordnung hängt nicht davon ab, ob die Anteile in Wertpapieren verbrieft sind"
    (a.classified == ({ a with certificated := !a.certificated } : Part).classified)]

def Part.presumptionRule (a : Part) : Guard := .all [
  a.scope presumptionSource,
  .check "Die Anteile überschreiten insgesamt den fünften Teil des Nennkapitals oder der Summe der Kapitalanteile" a.presumed]

def Part.aktgRule (a : Part) : Guard := .all [
  a.scope aktgSource,
  .check "Zugerechnet sind eigene Anteile, Anteile abhängiger Unternehmen und Anteile für Rechnung des Unternehmens" (a.claimedHeld == a.held),
  .check "Die Bezugsgröße ist um eigene Anteile des Unternehmens gemindert" (a.claimedBase == a.base)]

def Part.cooperativeRule (a : Part) : Guard := .all [
  a.scope cooperativeSource,
  .fact "Es handelt sich um die Mitgliedschaft in einer eingetragenen Genossenschaft" a.cooperative [cooperativeSource],
  .check "Die Mitgliedschaft ist keine Beteiligung" (!a.classified)]

def Part.affiliatedRule (a : Part) : Guard := .all [
  a.scope affiliatedSource,
  .fact "Das eine Unternehmen ist Mutterunternehmen des anderen nach § 290" a.group.controlsB [affiliatedSource],
  .check "Rechtsform und Sitz sind für die Einordnung ohne Belang"
    (a.group.parentChild == ({ a.group with legalFormB := "", seatB := "" } : Group).parentChild),
  .check "Die Unternehmen sind verbundene Unternehmen" a.group.parentChild]

def Part.siblingRule (a : Part) : Guard := .all [
  a.scope siblingSource,
  .fact "Das Mutterunternehmen beherrscht das erste Tochterunternehmen" a.group.controlsB [siblingSource],
  .fact "Das Mutterunternehmen beherrscht das zweite Tochterunternehmen" a.group.controlsC [siblingSource],
  .check "Die Tochterunternehmen sind untereinander verbundene Unternehmen" a.group.siblings]

def Part.findings (a : Part) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "participation" [participationSource] "Die Anteile sind eine Beteiligung" a.participationRule,
   b "certificate" [certificateSource] "Die Verbriefung der Anteile ist ohne Belang" a.certificateRule,
   b "presumption" [presumptionSource] "Eine Beteiligung wird vermutet" a.presumptionRule,
   b "aktg" [aktgSource] "Die Berechnung folgt § 16 Absatz 2 und 4 des Aktiengesetzes" a.aktgRule,
   b "cooperative" [cooperativeSource] "Die Genossenschaftsmitgliedschaft ist keine Beteiligung" a.cooperativeRule,
   b "affiliated" [affiliatedSource] "Mutter- und Tochterunternehmen sind verbundene Unternehmen" a.affiliatedRule,
   b "siblings" [siblingSource] "Tochterunternehmen desselben Mutterunternehmens sind untereinander verbunden" a.siblingRule]

structure Equity extends Ctx where
  -- Absatz 1
  nominal : Nat := 0
  notCalled : Nat := 0
  calledUnpaid : Nat := 0
  shownCapital : Nat := 0
  deductedNotCalled : Nat := 0
  deductedOpenly : Bool := false
  shownCalledCapital : Nat := 0
  calledInMainColumn : Bool := false
  shownCalledReceivable : Nat := 0
  receivableSeparate : Bool := false
  receivableLabelled : Bool := false
  -- Absatz 1a
  ownNominal : Option Nat := none
  ownComputedValue : Nat := 0
  ownCost : Nat := 0
  ownDeducted : Nat := 0
  ownInPreColumn : Bool := false
  ownDeductedOpenly : Bool := false
  reservesOpening : Int := 0
  reservesClosing : Int := 0
  ancillary : Nat := 0
  ancillaryExpensed : Nat := 0
  ancillaryCapitalised : Bool := false
  -- Absatz 1b
  sold : Evidence := .unknown
  deductionAfterSale : Nat := 0
  proceeds : Nat := 0
  offsetBefore : Nat := 0
  toReserves : Nat := 0
  toCapitalReserve : Nat := 0
  saleCosts : Nat := 0
  saleCostsExpensed : Nat := 0
  -- Absatz 2
  issueProceeds : Nat := 0
  issueNominal : Nat := 0
  premiumInReserve : Nat := 0
  optionProceeds : Nat := 0
  optionInReserve : Nat := 0
  preferencePayments : Nat := 0
  preferenceInReserve : Nat := 0
  otherPayments : Nat := 0
  otherInReserve : Nat := 0
  capitalReserveShown : Nat := 0
  -- Absatz 3
  profitReservesShown : Nat := 0
  formedThisYear : Nat := 0
  formedEarlier : Nat := 0
  legalReserve : Nat := 0
  statutoryReserve : Nat := 0
  otherProfitReserve : Nat := 0
  -- Absatz 4
  parentCarrying : Nat := 0
  parentReserveOpening : Nat := 0
  parentReserveClosing : Nat := 0
  parentReserveFromFree : Nat := 0
  freeReservesBefore : Nat := 0
  parentReserveAtPreparation : Bool := false
  parentReserveReleased : Nat := 0
  -- Absatz 5
  profitShare : Nat := 0
  dividendReceived : Nat := 0
  dividendClaimed : Nat := 0
  participationReserveFormed : Nat := 0
  participationReserveBlocked : Bool := false
  participationReserveOpening : Nat := 0
  participationReserveReleased : Nat := 0
  newlyReceived : Nat := 0
  -- § 270
  use : Use := .unused
  capitalReserveOpening : Nat := 0
  capitalReserveIn : Nat := 0
  capitalReserveOut : Nat := 0
  capitalReserveClosing : Int := 0
  capitalReserveAtPreparation : Bool := false
  profitReserveOpening : Nat := 0
  profitReserveRequiredIn : Nat := 0
  profitReserveRequiredOut : Nat := 0
  profitReserveClosing : Int := 0
  deriving Repr

def Equity.ownBasis (a : Equity) : Nat := a.ownNominal.getD a.ownComputedValue
def Equity.ownDifference (a : Equity) : Int := (a.ownCost : Int) - (a.ownBasis : Int)
def Equity.saleExcess (a : Equity) : Nat := a.proceeds - a.ownBasis
def Equity.saleToReserves (a : Equity) : Nat := min a.saleExcess a.offsetBefore
def Equity.parentNeeded (a : Equity) : Nat := a.parentReserveOpening - a.parentCarrying
def Equity.participationDifference (a : Equity) : Nat := a.profitShare - (a.dividendReceived + a.dividendClaimed)

def Equity.nominalRule (a : Equity) : Guard := .all [
  a.scope nominalSource,
  .check "Das gezeichnete Kapital ist mit dem Nennbetrag angesetzt" (a.shownCapital == a.nominal)]

def Equity.notCalledRule (a : Equity) : Guard := .all [
  a.scope notCalledSource,
  .check "Die nicht eingeforderten ausstehenden Einlagen sind vom gezeichneten Kapital abgesetzt" (a.deductedNotCalled == a.notCalled),
  .check "Der Abzug erfolgt offen" (a.notCalled == 0 || a.deductedOpenly)]

def Equity.calledCapitalRule (a : Equity) : Guard := .all [
  a.scope calledCapitalSource,
  .check "Der Posten „Eingefordertes Kapital“ entspricht dem Nennbetrag abzüglich der nicht eingeforderten Einlagen" (a.shownCalledCapital == a.nominal - a.notCalled),
  .check "Der Posten steht in der Hauptspalte der Passivseite" a.calledInMainColumn]

def Equity.calledReceivableRule (a : Equity) : Guard := .all [
  a.scope calledReceivableSource,
  .check "Der eingeforderte, aber nicht eingezahlte Betrag ist unter den Forderungen ausgewiesen" (a.shownCalledReceivable == a.calledUnpaid),
  .check "Der Posten ist gesondert ausgewiesen und entsprechend bezeichnet" (a.calledUnpaid == 0 || (a.receivableSeparate && a.receivableLabelled))]

def Equity.ownDeduct (a : Equity) : Guard := .all [
  a.scope ownDeductSource,
  .check "Abgesetzt ist der Nennbetrag, hilfsweise der rechnerische Wert der erworbenen eigenen Anteile" (a.ownDeducted == a.ownBasis),
  .check "Der Betrag steht in der Vorspalte" a.ownInPreColumn,
  .check "Der Abzug von dem Posten gezeichnetes Kapital erfolgt offen" a.ownDeductedOpenly]

def Equity.ownOffset (a : Equity) : Guard := .all [
  a.scope ownOffsetSource,
  .check "Der Unterschied zwischen Anschaffungskosten und Nennbetrag oder rechnerischem Wert ist mit den frei verfügbaren Rücklagen verrechnet"
    (a.reservesClosing == a.reservesOpening - a.ownDifference)]

def Equity.ancillaryRule (a : Equity) : Guard := .all [
  a.scope ancillarySource,
  .check "Die Anschaffungsnebenkosten sind Aufwand des Geschäftsjahrs" (a.ancillaryExpensed == a.ancillary),
  .check "Die Anschaffungsnebenkosten sind nicht in die Anschaffungskosten einbezogen" (!a.ancillaryCapitalised)]

def Equity.saleEnds (a : Equity) : Guard := .all [
  a.scope saleEndsSource,
  .fact "Die eigenen Anteile sind veräußert" a.sold [saleEndsSource],
  .check "Der Abzug vom gezeichneten Kapital entfällt" (a.deductionAfterSale == 0)]

def Equity.saleReserves (a : Equity) : Guard := .all [
  a.scope saleReservesSource,
  .fact "Die eigenen Anteile sind veräußert" a.sold [saleReservesSource],
  .check "Der den Nennbetrag übersteigende Erlös ist bis zur Höhe des verrechneten Betrags in die Rücklagen eingestellt"
    (a.toReserves == a.saleToReserves)]

def Equity.saleCapital (a : Equity) : Guard := .all [
  a.scope saleCapitalSource,
  .fact "Die eigenen Anteile sind veräußert" a.sold [saleCapitalSource],
  .check "Der darüber hinausgehende Betrag ist in die Kapitalrücklage nach Absatz 2 Nummer 1 eingestellt"
    (a.toCapitalReserve == a.saleExcess - a.saleToReserves)]

def Equity.saleCostsRule (a : Equity) : Guard := .all [
  a.scope saleCostsSource,
  .fact "Die eigenen Anteile sind veräußert" a.sold [saleCostsSource],
  .check "Die Nebenkosten der Veräußerung sind Aufwand des Geschäftsjahrs" (a.saleCostsExpensed == a.saleCosts)]

def Equity.premiumRule (a : Equity) : Guard := .all [
  a.scope premiumSource,
  .check "Das Aufgeld über dem Nennbetrag ist in die Kapitalrücklage eingestellt" (a.premiumInReserve == a.issueProceeds - a.issueNominal)]

def Equity.optionRule (a : Equity) : Guard := .all [
  a.scope optionSource,
  .check "Der Betrag für Wandlungs- und Optionsrechte ist in die Kapitalrücklage eingestellt" (a.optionInReserve == a.optionProceeds)]

def Equity.preferenceRule (a : Equity) : Guard := .all [
  a.scope preferenceSource,
  .check "Zuzahlungen gegen Gewährung eines Vorzugs sind in die Kapitalrücklage eingestellt" (a.preferenceInReserve == a.preferencePayments)]

def Equity.otherPaymentsRule (a : Equity) : Guard := .all [
  a.scope otherPaymentsSource,
  .check "Andere Zuzahlungen in das Eigenkapital sind in die Kapitalrücklage eingestellt" (a.otherInReserve == a.otherPayments)]

def Equity.capitalReserveRule (a : Equity) : Guard := .all [
  a.scope capitalReserveItemsSource,
  .check "Die Kapitalrücklage umfasst genau die Beträge der Nummern 1 bis 4"
    (a.capitalReserveShown == a.premiumInReserve + a.optionInReserve + a.preferenceInReserve + a.otherInReserve)]

def Equity.profitOrigin (a : Equity) : Guard := .all [
  a.scope profitOriginSource,
  .check "Als Gewinnrücklagen sind nur Beträge aus dem Ergebnis dieses oder früherer Geschäftsjahre ausgewiesen"
    (a.profitReservesShown ≤ a.formedThisYear + a.formedEarlier)]

def Equity.profitKinds (a : Equity) : Guard := .all [
  a.scope profitKindsSource,
  .check "Die Gewinnrücklagen bestehen aus gesetzlichen, satzungsmäßigen und anderen Gewinnrücklagen"
    (a.profitReservesShown == a.legalReserve + a.statutoryReserve + a.otherProfitReserve)]

def Equity.parentReserve (a : Equity) : Guard := .all [
  a.scope parentReserveSource,
  .any [.check "Es sind keine Anteile an dem herrschenden Unternehmen aktiviert" (a.parentCarrying == 0),
        .check "Für die Anteile ist eine Rücklage gebildet" (0 < a.parentReserveClosing)]]

def Equity.parentAmount (a : Equity) : Guard := .all [
  a.scope parentAmountSource,
  .check "Die Rücklage entspricht dem angesetzten Betrag der Anteile" (a.parentReserveClosing == a.parentCarrying)]

def Equity.parentFree (a : Equity) : Guard := .all [
  a.scope parentFreeSource,
  .check "Die Rücklage ist bereits bei der Aufstellung der Bilanz gebildet" a.parentReserveAtPreparation,
  .check "Die Rücklage stammt aus vorhandenen frei verfügbaren Rücklagen" (a.parentReserveFromFree ≤ a.freeReservesBefore)]

def Equity.parentRelease (a : Equity) : Guard := .all [
  a.scope parentReleaseSource,
  .check "Die Rücklage ist in Höhe des Rückgangs des angesetzten Betrags aufgelöst" (a.parentReserveReleased == a.parentNeeded)]

def Equity.participationReserve (a : Equity) : Guard := .all [
  a.scope participationReserveSource,
  .check "Der nicht eingegangene und nicht beanspruchte Ergebnisanteil ist in die Rücklage eingestellt" (a.participationReserveFormed == a.participationDifference),
  .check "Die Rücklage darf nicht ausgeschüttet werden" (a.participationDifference == 0 || a.participationReserveBlocked)]

def Equity.participationRelease (a : Equity) : Guard := .all [
  a.scope participationReleaseSource,
  .check "Die Rücklage ist in Höhe der vereinnahmten oder beanspruchten Beträge aufgelöst"
    (a.participationReserveReleased == min a.participationReserveOpening a.newlyReceived)]

def Equity.capitalReserveMoves (a : Equity) : Guard := .all [
  a.scope capitalReserveSource,
  .check "Einstellungen in die Kapitalrücklage und ihre Auflösung sind in der Bilanz berücksichtigt"
    (a.capitalReserveClosing == (a.capitalReserveOpening : Int) + (a.capitalReserveIn : Int) - (a.capitalReserveOut : Int)),
  .check "Sie sind bereits bei der Aufstellung der Bilanz vorgenommen" a.capitalReserveAtPreparation]

def Equity.profitReserveMoves (a : Equity) : Guard := .all [
  a.scope profitReserveSource,
  .check "Die Bilanz berücksichtigt die Verwendung des Jahresergebnisses" (a.use != .unused),
  .check "Vorgeschriebene und beschlossene Entnahmen und Einstellungen bei den Gewinnrücklagen sind berücksichtigt"
    (a.profitReserveClosing == (a.profitReserveOpening : Int) + (a.profitReserveRequiredIn : Int) - (a.profitReserveRequiredOut : Int))]

def Equity.findings (a : Equity) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "nominal" [nominalSource] "Das gezeichnete Kapital steht mit dem Nennbetrag" a.nominalRule,
   b "not-called" [notCalledSource] "Nicht eingeforderte Einlagen sind offen abgesetzt" a.notCalledRule,
   b "called-capital" [calledCapitalSource] "Das eingeforderte Kapital steht in der Hauptspalte" a.calledCapitalRule,
   b "called-receivable" [calledReceivableSource] "Eingeforderte, nicht eingezahlte Beträge stehen unter den Forderungen" a.calledReceivableRule,
   b "own-deduct" [ownDeductSource] "Eigene Anteile sind in der Vorspalte offen abgesetzt" a.ownDeduct,
   b "own-offset" [ownOffsetSource] "Der Unterschiedsbetrag ist mit den frei verfügbaren Rücklagen verrechnet" a.ownOffset,
   b "ancillary" [ancillarySource] "Anschaffungsnebenkosten sind Aufwand" a.ancillaryRule,
   b "sale-ends" [saleEndsSource] "Nach der Veräußerung entfällt der Abzug" a.saleEnds,
   b "sale-reserves" [saleReservesSource] "Der Mehrerlös ist bis zum verrechneten Betrag in die Rücklagen eingestellt" a.saleReserves,
   b "sale-capital" [saleCapitalSource] "Der übrige Mehrerlös ist in die Kapitalrücklage eingestellt" a.saleCapital,
   b "sale-costs" [saleCostsSource] "Veräußerungsnebenkosten sind Aufwand" a.saleCostsRule,
   b "capital-reserve" [capitalReserveItemsSource] "Die Kapitalrücklage umfasst die vier Arten von Beträgen" a.capitalReserveRule,
   b "premium" [premiumSource] "Das Aufgeld steht in der Kapitalrücklage" a.premiumRule,
   b "option" [optionSource] "Wandlungs- und Optionsrechte stehen in der Kapitalrücklage" a.optionRule,
   b "preference" [preferenceSource] "Zuzahlungen für Vorzüge stehen in der Kapitalrücklage" a.preferenceRule,
   b "other-payments" [otherPaymentsSource] "Andere Zuzahlungen stehen in der Kapitalrücklage" a.otherPaymentsRule,
   b "profit-origin" [profitOriginSource] "Gewinnrücklagen stammen aus dem Ergebnis" a.profitOrigin,
   b "profit-kinds" [profitKindsSource] "Gewinnrücklagen bestehen aus gesetzlichen, satzungsmäßigen und anderen Rücklagen" a.profitKinds,
   b "parent-reserve" [parentReserveSource] "Für Anteile am herrschenden Unternehmen ist eine Rücklage gebildet" a.parentReserve,
   b "parent-amount" [parentAmountSource] "Die Rücklage entspricht dem angesetzten Betrag" a.parentAmount,
   b "parent-free" [parentFreeSource] "Die Rücklage stammt aus frei verfügbaren Rücklagen und ist bei der Aufstellung gebildet" a.parentFree,
   b "parent-release" [parentReleaseSource] "Die Rücklage ist bei Abgang oder Abwertung aufgelöst" a.parentRelease,
   b "participation-reserve" [participationReserveSource] "Der Ergebnisanteil an Beteiligungen ist in eine gesperrte Rücklage eingestellt" a.participationReserve,
   b "participation-release" [participationReleaseSource] "Die Beteiligungsrücklage ist bei Vereinnahmung aufgelöst" a.participationRelease,
   b "capital-reserve-moves" [capitalReserveSource] "Kapitalrücklagenbewegungen sind bei der Aufstellung vorgenommen" a.capitalReserveMoves,
   b "profit-reserve-moves" [profitReserveSource] "Gewinnrücklagenbewegungen sind bei der Aufstellung berücksichtigt" a.profitReserveMoves]

/-! ### § 274: Latente Steuern -/

inductive DiffKind where
  | taxable | deductible
  deriving BEq, DecidableEq, Repr

inductive DiffStatus where
  | pending | occurred | lapsed
  deriving BEq, DecidableEq, Repr

inductive DiffOrigin where
  | ordinary | minimumTaxAct | foreignMinimumTax
  deriving BEq, DecidableEq, Repr

/-- Differenz zwischen handelsrechtlichem und steuerlichem Wertansatz; Beträge in Euro, Sätze in Promille. -/
structure Diff where
  kind : DiffKind
  amount : Nat
  /-- Unternehmensindividueller Steuersatz im Zeitpunkt des Abbaus. -/
  rate : Nat
  usedRate : Nat
  status : DiffStatus := .pending
  origin : DiffOrigin := .ordinary
  considered : Bool := true
  released : Bool := false
  deriving Repr

def Diff.counts (d : Diff) : Bool := d.status == .pending && d.origin == .ordinary
def Diff.tax (d : Diff) : Nat := d.amount * d.rate / 1000

structure Tax extends Ctx where
  small : Evidence := .unknown
  diffs : List Diff := []
  /-- Erwartete Verlustverrechnung je Jahr, beginnend mit dem nächsten Geschäftsjahr. -/
  lossUse : List Nat := []
  lossRate : Nat := 0
  lossReliefIncluded : Nat := 0
  gross : Bool := false
  electActive : Bool := false
  claimedPassive : Nat := 0
  claimedActive : Nat := 0
  openingPassive : Nat := 0
  openingActive : Nat := 0
  plExpense : Int := 0
  plSeparate : Bool := false
  plLabelled : Bool := false
  discounted : Bool := false
  deriving Repr

def Tax.burden (a : Tax) : Nat := ((a.diffs.filter fun d => d.counts && d.kind == .taxable).map Diff.tax).sum
def Tax.deductible (a : Tax) : Nat := ((a.diffs.filter fun d => d.counts && d.kind == .deductible).map Diff.tax).sum
def Tax.lossRelief (a : Tax) : Nat := (a.lossUse.take 5).sum * a.lossRate / 1000
def Tax.relief (a : Tax) : Nat := a.deductible + a.lossRelief
def Tax.passiveExpected (a : Tax) : Nat := if a.gross then a.burden else a.burden - a.relief
def Tax.activeExpected (a : Tax) : Nat := if !a.electActive then 0 else if a.gross then a.relief else a.relief - a.burden
def Tax.openingNet (a : Tax) : Int := (a.openingPassive : Int) - (a.openingActive : Int)
def Tax.closingNet (a : Tax) : Int := (a.claimedPassive : Int) - (a.claimedActive : Int)

/-- Eine kleine Kapitalgesellschaft ist von § 274 befreit (§ 274a Nummer 4). -/
def Tax.guarded (a : Tax) (src : String) (g : Guard) : Guard := .all [
  a.scope src,
  .any [.fact "Die Gesellschaft ist eine kleine Kapitalgesellschaft und von § 274 befreit (§ 274a Nummer 4)" a.small [src], g]]

def Tax.passive (a : Tax) : Guard := a.guarded deferredPassiveSource
  (.check "Die Steuerbelastung ist insgesamt als passive latente Steuern angesetzt" (a.claimedPassive == a.passiveExpected))

def Tax.active (a : Tax) : Guard := a.guarded deferredActiveSource
  (.check "Die Steuerentlastung ist nur bei Ausübung des Wahlrechts und in richtiger Höhe als aktive latente Steuern angesetzt"
    (if a.electActive then a.claimedActive == a.activeExpected else a.claimedActive == 0))

def Tax.grossRule (a : Tax) : Guard := .all [
  a.scope deferredGrossSource,
  .check "Belastung und Entlastung sind unverrechnet angesetzt" a.gross,
  .check "Die passiven latenten Steuern entsprechen der gesamten Steuerbelastung" (a.claimedPassive == a.burden),
  .check "Die aktiven latenten Steuern entsprechen der gesamten Steuerentlastung, soweit sie angesetzt werden"
    (a.claimedActive == (if a.electActive then a.relief else 0))]

def Tax.lossRule (a : Tax) : Guard := a.guarded lossCarrySource
  (.check "Verlustvorträge sind nur mit der in den nächsten fünf Jahren erwarteten Verlustverrechnung berücksichtigt"
    (a.lossReliefIncluded == a.lossRelief))

def Tax.rateRule (a : Tax) : Guard := a.guarded rateSource (.all [
  .check "Es gelten die unternehmensindividuellen Steuersätze im Zeitpunkt des Abbaus" (a.diffs.all fun d => d.usedRate == d.rate),
  .check "Die Beträge sind nicht abgezinst" (!a.discounted)])

def Tax.releaseRule (a : Tax) : Guard := a.guarded releaseSource
  (.check "Posten sind aufgelöst, sobald die Steuerbe- oder -entlastung eintritt oder mit ihr nicht mehr zu rechnen ist, und nicht früher"
    (a.diffs.all fun d => d.released == (d.status != .pending)))

def Tax.plRule (a : Tax) : Guard := a.guarded plSource (.all [
  .check "Der Aufwand oder Ertrag entspricht der Veränderung der bilanzierten latenten Steuern" (a.plExpense == a.closingNet - a.openingNet),
  .check "Er steht gesondert unter dem Posten „Steuern vom Einkommen und vom Ertrag“" (a.plSeparate && a.plLabelled)])

def Tax.minDomestic (a : Tax) : Guard := a.guarded minTaxDomesticSource
  (.check "Differenzen aus dem Mindeststeuergesetz sind nicht berücksichtigt" (a.diffs.all fun d => d.origin != .minimumTaxAct || !d.considered))

def Tax.minForeign (a : Tax) : Guard := a.guarded minTaxForeignSource
  (.check "Differenzen aus einem ausländischen Mindeststeuergesetz sind nicht berücksichtigt" (a.diffs.all fun d => d.origin != .foreignMinimumTax || !d.considered))

def Tax.minTax (a : Tax) : Guard := .all [a.scope minTaxSource, a.minDomestic, a.minForeign]

def Tax.findings (a : Tax) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "passive" [deferredPassiveSource] "Die Steuerbelastung ist als passive latente Steuern angesetzt" a.passive,
   b "active" [deferredActiveSource] "Die Steuerentlastung ist nur nach dem Wahlrecht als aktive latente Steuern angesetzt" a.active,
   b "gross" [deferredGrossSource] "Belastung und Entlastung sind unverrechnet angesetzt" a.grossRule,
   b "loss" [lossCarrySource] "Verlustvorträge sind auf fünf Jahre begrenzt berücksichtigt" a.lossRule,
   b "rate" [rateSource] "Es gelten die individuellen Steuersätze ohne Abzinsung" a.rateRule,
   b "release" [releaseSource] "Die Posten sind bei Eintritt oder Wegfall aufgelöst" a.releaseRule,
   b "pl" [plSource] "Die Veränderung steht gesondert unter den Steuern vom Einkommen und vom Ertrag" a.plRule,
   b "min-tax" [minTaxSource] "Differenzen aus Mindeststeuergesetzen bleiben außer Ansatz" a.minTax,
   b "min-tax-domestic" [minTaxDomesticSource] "Differenzen aus dem Mindeststeuergesetz bleiben außer Ansatz" a.minDomestic,
   b "min-tax-foreign" [minTaxForeignSource] "Differenzen aus ausländischen Mindeststeuergesetzen bleiben außer Ansatz" a.minForeign]

/-! ### § 274a: Größenabhängige Erleichterungen -/

inductive Provision where
  | receivablesExplanation | liabilitiesExplanation | discountItem | deferredTaxes
  /-- Eine Vorschrift, von der § 274a nicht befreit (etwa § 268 Absatz 4 Satz 1). -/
  | receivablesTerm
  deriving BEq, DecidableEq, Repr

def Provision.relieved : Provision → Bool
  | .receivablesTerm => false
  | _ => true

structure Relief extends Ctx where
  small : Evidence := .unknown
  omitted : List Provision := []
  deriving Repr

def Relief.only (a : Relief) : Guard :=
  .check "Es bleiben nur Vorschriften unangewendet, von denen § 274a befreit" (a.omitted.all Provision.relieved)

def Relief.exempt (a : Relief) (src : String) (p : Provision) : Guard := .all [
  a.scope src,
  .fact "Die Gesellschaft ist eine kleine Kapitalgesellschaft" a.small [src],
  .check "Die Gesellschaft wendet die Vorschrift nicht an" (a.omitted.contains p),
  a.only]

def Relief.general (a : Relief) : Guard := .all [
  a.scope smallReliefSource,
  .fact "Die Gesellschaft ist eine kleine Kapitalgesellschaft" a.small [smallReliefSource],
  .check "Die Gesellschaft wendet mindestens eine der genannten Vorschriften nicht an" (!a.omitted.isEmpty),
  a.only]

def Relief.findings (a : Relief) : List (Branch String) :=
  let b := branch a.name a.atTime.tick?
  [b "general" [smallReliefSource] "Die kleine Kapitalgesellschaft ist von den genannten Vorschriften befreit" a.general,
   b "receivables" [smallReceivablesSource] "Die Erläuterung bestimmter Forderungen entfällt" (a.exempt smallReceivablesSource .receivablesExplanation),
   b "liabilities" [smallLiabilitiesSource] "Die Erläuterung bestimmter Verbindlichkeiten entfällt" (a.exempt smallLiabilitiesSource .liabilitiesExplanation),
   b "discount" [smallDiscountSource] "Der Ausweis des Rechnungsabgrenzungsunterschieds entfällt" (a.exempt smallDiscountSource .discountItem),
   b "deferred-taxes" [smallDeferredSource] "Die Abgrenzung latenter Steuern entfällt" (a.exempt smallDeferredSource .deferredTaxes)]

namespace Examples

def evaluation : Moment := ⟨date("2026-12-11"), 0⟩
def ctx : Ctx :=
  { name := "Jahresabschluss 2025", atTime := evaluation, pinnedVersionApplies := .yes, capitalCompany := .yes }

/-! #### § 264c -/

def pg : Pg :=
  { ctx with
    partnership := .yes,
    holders := [⟨"Darlehen an Gesellschafter", true, false, false, false⟩,
                ⟨"Forderung gegen Gesellschafter", false, true, false, false⟩,
                ⟨"Verbindlichkeit gegenüber Gesellschaftern unter den sonstigen Verbindlichkeiten", false, true, true, true⟩],
    holdersException := .no,
    equityItems := [.capitalShares, .reserves, .carryforward, .result],
    general := { share := 100000, loss := 150000, shownShare := 0, shownUncovered := 50000,
                 uncoveredLabelled := true, uncoveredAtEnd := true, obligation := .no },
    limited := { share := 50000, loss := 20000, shownShare := 30000, paid := 50000, withdrawal := 5000,
                 shownWithdrawalReceivable := 5000, obligation := .yes },
    limitedSeparate := true,
    reservesShown := 40000, reservesByAgreement := 40000,
    registeredLiability := 100000, paidLiability := 60000, annexUnpaid := 40000,
    partnerTaxShown := true, partnerTaxAfterResult := true, partnerTaxOpen := true,
    partnerTaxAmount := 60000, annualResult := 200000, complementaryRate := 300,
    complementaryLine := .affiliated,
    capitalisedShares := 25000, counterItem := 25000, counterItemAfterEquity := true, counterItemLabelled := true,
    abridged := .no, abridgedFollowsElection := false, equityAbridged := 120000, equityByParagraphs := 120000 }

def pgGeneralObligation : Pg :=
  { pg with general := { share := 100000, loss := 150000, shownShare := 0, shownReceivable := 50000, obligation := .yes } }

theorem partnership_equity_follows_loss_obligation_and_agreement_rules :
    pg.holdersSeparate.established ∧ pg.holdersMarked.established ∧ pg.equityRule.established ∧ pg.sharesRule.established ∧
    pg.lossRule.established ∧ pg.receivableRule.established ∧ pg.uncoveredRule.established ∧ pg.limitedRule.established ∧
    pg.limitedClaim.established ∧ pg.reservesRule.established ∧ pg.liabilitySums.established ∧ pg.privateRule.established ∧
    pg.partnerTaxRule.established ∧ pg.complementaryRule.established ∧ pg.counterItemRule.established ∧
    pg.abridgedRule.established ∧ pg.amountsRule.established ∧
    -- Verlustabschreibung und Zahlungsverpflichtung
    pgGeneralObligation.receivableRule.established ∧ pgGeneralObligation.uncoveredRule.established ∧
    pgGeneralObligation.lossRule.established ∧
    ({ pgGeneralObligation with general := { pgGeneralObligation.general with shownReceivable := 0 } } : Pg).receivableRule.established false ∧
    ({ pg with general := { pg.general with shownReceivable := 50000 } } : Pg).receivableRule.established false ∧
    !({ pg with general := { pg.general with obligation := .unknown } } : Pg).uncoveredRule.established ∧
    !({ pg with general := { pg.general with obligation := .unknown } } : Pg).receivableRule.established ∧
    ({ pg with general := { pg.general with shownShare := 10000 } } : Pg).lossRule.established false ∧
    ({ pg with general := { pg.general with shownUncovered := 40000 } } : Pg).uncoveredRule.established false ∧
    ({ pg with general := { pg.general with uncoveredAtEnd := false } } : Pg).uncoveredRule.established false ∧
    ({ pg with general := { pg.general with uncoveredLabelled := false } } : Pg).uncoveredRule.established false ∧
    -- Kommanditisten
    ({ pg with limitedSeparate := false } : Pg).limitedRule.established false ∧
    ({ pg with limited := { pg.limited with obligation := .no } } : Pg).limitedClaim.established false ∧
    ({ pg with limited := { pg.limited with shownWithdrawalReceivable := 6000 } } : Pg).limitedClaim.established false ∧
    ({ pg with limited := { pg.limited with withdrawal := 0, shownWithdrawalReceivable := 0 } } : Pg).limitedClaim.established ∧
    ({ pg with limited := { pg.limited with obligation := .no, shownWithdrawalReceivable := 0 } } : Pg).limitedClaim.established ∧
    pg.limited.withdrawalCap == 5000 ∧
    ({ pg.limited with share := 90000, loss := 0, shownShare := 90000, paid := 50000, withdrawal := 60000 } : Partner).withdrawalCap == 20000 ∧
    ({ pg.limited with share := 90000, loss := 0, shownShare := 90000, paid := 50000, withdrawal := 30000 } : Partner).withdrawalCap == 0 ∧
    -- Eigenkapitalposten, Rücklagen, Haftsummen
    ({ pg with equityItems := [.subscribedCapital, .reserves, .carryforward, .result] } : Pg).equityRule.established false ∧
    ({ pg with equityItems := [.subscribedCapital, .reserves, .carryforward, .result] } : Pg).sharesRule.established false ∧
    ({ pg with equityItems := [.capitalShares, .subscribedCapital, .reserves, .carryforward, .result] } : Pg).sharesRule.established false ∧
    ({ pg with reservesShown := 50000 } : Pg).reservesRule.established false ∧
    ({ pg with annexUnpaid := 0 } : Pg).liabilitySums.established false ∧
    ({ pg with registeredLiability := 60000, annexUnpaid := 0 } : Pg).liabilitySums.established ∧
    -- Gesellschafterposten
    ({ pg with holders := [⟨"Darlehen an Gesellschafter", false, false, false, false⟩] } : Pg).holdersSeparate.established false ∧
    ({ pg with holders := [⟨"Darlehen an Gesellschafter", false, false, false, false⟩], holdersException := .yes } : Pg).holdersSeparate.established ∧
    !({ pg with holders := [⟨"Darlehen an Gesellschafter", false, false, false, false⟩], holdersException := .unknown } : Pg).holdersSeparate.established ∧
    ({ pg with holders := [⟨"Verbindlichkeit unter anderem Posten", false, true, true, false⟩] } : Pg).holdersMarked.established false ∧
    -- Privatvermögen, Steueraufwand, Komplementärgesellschaft, Sonderposten, verkürzte Bilanz
    ({ pg with privateAssets := 10000 } : Pg).privateRule.established false ∧
    ({ pg with privateItems := 500 } : Pg).privateRule.established false ∧
    ({ pg with partnerTaxAmount := 50000 } : Pg).partnerTaxRule.established false ∧
    ({ pg with partnerTaxOpen := false } : Pg).partnerTaxRule.established false ∧
    ({ pg with partnerTaxAfterResult := false } : Pg).partnerTaxRule.established false ∧
    ({ pg with partnerTaxShown := false, partnerTaxAmount := 0 } : Pg).partnerTaxRule.established ∧
    ({ pg with complementaryLine := .participation } : Pg).complementaryRule.established ∧
    ({ pg with complementaryLine := .other } : Pg).complementaryRule.established false ∧
    ({ pg with counterItem := 0 } : Pg).counterItemRule.established false ∧
    ({ pg with counterItemAfterEquity := false } : Pg).counterItemRule.established false ∧
    ({ pg with abridged := .yes } : Pg).abridgedRule.established false ∧
    ({ pg with abridged := .yes, abridgedFollowsElection := true } : Pg).abridgedRule.established ∧
    ({ pg with equityAbridged := 100000 } : Pg).amountsRule.established false ∧
    ({ pg with partnership := .no } : Pg).lossRule.established false := by
  decide +kernel

/-! #### § 265 -/

def lines : List Line :=
  [⟨"Forderungen aus Lieferungen und Leistungen", 250000, 230000, true, true⟩,
   ⟨"Rückstellungen für Pensionen", 0, 0, false, false⟩,
   ⟨"Sonstige Verbindlichkeiten", 40000, 0, true, true⟩]

def general : General :=
  { ctx with
    formChanged := false, specialCircumstances := .no, lines := lines,
    incomparable := .no, priorAdjusted := .no, multipleItems := .no, clarityRequiresNote := .no,
    branchLayouts := 1, subdivided := false, prescribedKept := true, newItems := false, coveredByPrescribed := .no,
    particularitiesRequireChange := .no, combined := false, formblattPrescribed := .no,
    immaterial := .no, clarityGain := .no }

def generalClarity : General :=
  { general with combined := true, clarityGain := .yes, annexSeparate := true }

theorem general_principles_hold_unless_a_condition_fails :
    general.formRule.established ∧ general.formAnnex.established ∧ general.priorRule.established ∧
    general.incomparableRule.established ∧ general.adjustedRule.established ∧ general.multiRule.established ∧
    general.branchRule.established ∧ general.branchAnnex.established ∧ general.subdivision.established ∧
    general.newItem.established ∧ general.arabicRule.established ∧ general.combineRule.established ∧
    general.emptyRule.established ∧ general.immaterialRule.established false ∧ general.clarityRule.established false ∧
    -- Stetigkeit
    ({ general with formChanged := true, specialCircumstances := .yes, annexStatesDeviation := true, annexReasonsDeviation := true } : General).formRule.established ∧
    ({ general with formChanged := true, specialCircumstances := .yes, annexStatesDeviation := true, annexReasonsDeviation := true } : General).formAnnex.established ∧
    ({ general with formChanged := true, specialCircumstances := .no } : General).formRule.established false ∧
    ({ general with formChanged := true, specialCircumstances := .yes, annexStatesDeviation := true } : General).formAnnex.established false ∧
    ({ general with formChanged := true, specialCircumstances := .yes, annexReasonsDeviation := true } : General).formAnnex.established false ∧
    -- Vorjahresbeträge
    ({ general with lines := [⟨"Umsatzerlöse", 1000, 900, true, false⟩] } : General).priorRule.established false ∧
    ({ general with incomparable := .yes } : General).incomparableRule.established false ∧
    ({ general with incomparable := .yes, annexNotesIncomparable := true, annexExplainsIncomparable := true } : General).incomparableRule.established ∧
    ({ general with incomparable := .yes, annexNotesIncomparable := true } : General).incomparableRule.established false ∧
    !({ general with incomparable := .unknown } : General).incomparableRule.established ∧
    ({ general with priorAdjusted := .yes, annexNotesAdjustment := true } : General).adjustedRule.established false ∧
    ({ general with priorAdjusted := .yes, annexNotesAdjustment := true, annexExplainsAdjustment := true } : General).adjustedRule.established ∧
    -- Mitzugehörigkeit
    ({ general with multipleItems := .yes, clarityRequiresNote := .yes } : General).multiRule.established false ∧
    ({ general with multipleItems := .yes, clarityRequiresNote := .yes, noteInAnnex := true } : General).multiRule.established ∧
    ({ general with multipleItems := .yes, clarityRequiresNote := .no } : General).multiRule.established ∧
    -- Geschäftszweige
    ({ general with branchLayouts := 2 } : General).branchRule.established false ∧
    ({ general with branchLayouts := 2, mainLayoutApplied := true, supplementedLayouts := 1 } : General).branchRule.established ∧
    ({ general with branchLayouts := 3, mainLayoutApplied := true, supplementedLayouts := 1 } : General).branchRule.established false ∧
    ({ general with branchLayouts := 2, mainLayoutApplied := true, supplementedLayouts := 1 } : General).branchAnnex.established false ∧
    ({ general with branchLayouts := 2, supplementInAnnex := true, supplementReasoned := true } : General).branchAnnex.established ∧
    -- Untergliederung, neue Posten, arabische Posten
    ({ general with subdivided := true, prescribedKept := false } : General).subdivision.established false ∧
    ({ general with subdivided := true, prescribedKept := true } : General).subdivision.established ∧
    ({ general with newItems := true, coveredByPrescribed := .yes } : General).newItem.established false ∧
    ({ general with newItems := true, coveredByPrescribed := .no } : General).newItem.established ∧
    !({ general with newItems := true, coveredByPrescribed := .unknown } : General).newItem.established ∧
    ({ general with particularitiesRequireChange := .yes } : General).arabicRule.established false ∧
    ({ general with particularitiesRequireChange := .yes, arabicChanged := true } : General).arabicRule.established ∧
    ({ general with particularitiesRequireChange := .yes, arabicChanged := true, otherItemsChanged := true } : General).arabicRule.established false ∧
    -- Zusammenfassung
    generalClarity.combineRule.established ∧ generalClarity.clarityRule.established ∧
    ({ generalClarity with annexSeparate := false } : General).combineRule.established false ∧
    ({ generalClarity with annexSeparate := false } : General).clarityRule.established false ∧
    ({ general with combined := true, immaterial := .yes } : General).combineRule.established ∧
    ({ general with combined := true, immaterial := .yes } : General).immaterialRule.established ∧
    ({ general with combined := true, immaterial := .yes, formblattPrescribed := .yes } : General).combineRule.established false ∧
    ({ general with combined := true, immaterial := .no, clarityGain := .no } : General).combineRule.established false ∧
    -- Leerposten
    ({ general with lines := [⟨"Rückstellungen für Pensionen", 0, 5000, false, false⟩] } : General).emptyRule.established false ∧
    ({ general with lines := [⟨"Rückstellungen für Pensionen", 0, 0, false, false⟩] } : General).emptyRule.established ∧
    ({ general with lines := [⟨"Rückstellungen für Pensionen", 3000, 0, false, false⟩] } : General).emptyRule.established false ∧
    ({ general with pinnedVersionApplies := .no } : General).formRule.established false := by
  decide +kernel

/-! #### § 268 -/

def items : Items :=
  { ctx with
    small := .no, use := .partly, result := 80000, carry := 20000, withdrawals := 10000, transfers := 30000,
    distribution := 0, balanceProfit := 80000, showsBalanceProfit := true, showsResultAndCarry := false,
    carryInBalance := true, assets := 900000, liabilitiesWithoutEquity := 700000, equityLeft := 200000,
    receivables := [⟨"Forderungen aus Lieferungen und Leistungen", 120000, some 120000⟩,
                    ⟨"Sonstige Vermögensgegenstände", 0, none⟩],
    afterDateAssets := 0, afterDateAssetsLarge := .no,
    liabilities := [⟨"Verbindlichkeiten gegenüber Kreditinstituten", 50000, 300000, some 50000, some 300000⟩],
    advancesReceived := 40000, advancesDeducted := 15000, advancesDeductedOpenly := true, advancesShown := 25000,
    afterDateLiabilities := 0, afterDateLiabilitiesLarge := .no,
    discount := 8000, discountStated := 8000, discountSeparate := true,
    contingents := [⟨"Bürgschaft für Tochterunternehmen", true, true, true, true, false, true, true⟩,
                    ⟨"Pensionsverpflichtung aus Altzusage", true, true, false, false, true, false, true⟩] }

def itemsDeficit : Items :=
  { items with use := .unused, equityLeft := 0, assets := 500000, liabilitiesWithoutEquity := 620000,
               shownDeficit := 120000, deficitLast := true, deficitLabelled := true }

theorem item_rules_follow_notes_deficit_advances_and_contingencies :
    items.resultUse.established ∧ items.balanceProfitRule.established ∧ items.carryRule.established ∧
    items.deficitRule.established ∧ items.receivablesRule.established ∧ items.afterDateAssetsRule.established ∧
    items.liabilitiesRule.established ∧ items.advancesRule.established ∧ items.afterDateLiabilitiesRule.established ∧
    items.discountRule.established ∧ items.contingentRule.established ∧ items.contingentAnnex.established ∧
    items.contingentSecurity.established ∧ items.contingentPension.established ∧
    -- Verwendung des Jahresergebnisses
    ({ items with use := .unused } : Items).resultUse.established false ∧
    ({ items with use := .unused } : Items).balanceProfitRule.established false ∧
    ({ items with balanceProfit := 90000 } : Items).balanceProfitRule.established false ∧
    ({ items with showsResultAndCarry := true } : Items).balanceProfitRule.established false ∧
    ({ items with carryInBalance := false } : Items).balanceProfitRule.established false ∧
    ({ items with carryInBalance := false, carryInAnnex := true } : Items).carryRule.established ∧
    ({ items with carryInBalance := false } : Items).carryRule.established false ∧
    ({ items with carry := 0, balanceProfit := 60000, carryInBalance := false } : Items).balanceProfitRule.established ∧
    ({ items with use := .full, distribution := 80000 } : Items).resultUse.established ∧
    ({ items with use := .full, distribution := 90000 } : Items).resultUse.established false ∧
    -- Fehlbetrag
    itemsDeficit.deficitRule.established ∧ itemsDeficit.deficit == 120000 ∧
    ({ itemsDeficit with shownDeficit := 100000 } : Items).deficitRule.established false ∧
    ({ itemsDeficit with deficitLast := false } : Items).deficitRule.established false ∧
    ({ itemsDeficit with deficitLabelled := false } : Items).deficitRule.established false ∧
    ({ itemsDeficit with equityLeft := 10000 } : Items).deficitRule.established false ∧
    -- Forderungen und Verbindlichkeiten
    ({ items with receivables := [⟨"Forderungen", 120000, none⟩] } : Items).receivablesRule.established false ∧
    ({ items with receivables := [⟨"Forderungen", 120000, some 100000⟩] } : Items).receivablesRule.established false ∧
    ({ items with liabilities := [⟨"Verbindlichkeiten", 50000, 300000, some 50000, none⟩] } : Items).liabilitiesRule.established false ∧
    ({ items with afterDateAssets := 80000, afterDateAssetsLarge := .yes } : Items).afterDateAssetsRule.established false ∧
    ({ items with afterDateAssets := 80000, afterDateAssetsLarge := .yes, afterDateAssetsExplained := true } : Items).afterDateAssetsRule.established ∧
    ({ items with afterDateAssets := 80000, afterDateAssetsLarge := .yes, small := .yes } : Items).afterDateAssetsRule.established ∧
    ({ items with afterDateAssets := 800, afterDateAssetsLarge := .no } : Items).afterDateAssetsRule.established ∧
    !({ items with afterDateAssets := 80000, afterDateAssetsLarge := .unknown } : Items).afterDateAssetsRule.established ∧
    ({ items with afterDateLiabilities := 90000, afterDateLiabilitiesLarge := .yes } : Items).afterDateLiabilitiesRule.established false ∧
    ({ items with afterDateLiabilities := 90000, afterDateLiabilitiesLarge := .yes, afterDateLiabilitiesExplained := true } : Items).afterDateLiabilitiesRule.established ∧
    -- Anzahlungen
    ({ items with advancesShown := 40000 } : Items).advancesRule.established false ∧
    ({ items with advancesDeductedOpenly := false } : Items).advancesRule.established false ∧
    ({ items with advancesDeducted := 50000, advancesShown := 0 } : Items).advancesRule.established false ∧
    ({ items with advancesDeducted := 0, advancesDeductedOpenly := false, advancesShown := 40000 } : Items).advancesRule.established ∧
    -- Unterschiedsbetrag
    ({ items with discountSeparate := false } : Items).discountRule.established false ∧
    ({ items with discountSeparate := false, discountInAnnex := true } : Items).discountRule.established ∧
    ({ items with discountStated := 5000 } : Items).discountRule.established false ∧
    ({ items with discountSeparate := false, small := .yes } : Items).discountRule.established ∧
    -- Haftungsverhältnisse
    ({ items with contingents := [⟨"Bürgschaft", false, true, false, false, false, false, false⟩] } : Items).contingentAnnex.established false ∧
    ({ items with contingents := [⟨"Grundschuld", true, true, true, false, false, false, false⟩] } : Items).contingentSecurity.established false ∧
    ({ items with contingents := [⟨"Grundschuld", true, false, false, false, false, false, false⟩] } : Items).contingentSecurity.established false ∧
    ({ items with contingents := [⟨"Pension", true, true, false, false, true, false, false⟩] } : Items).contingentPension.established false ∧
    ({ items with contingents := [⟨"Pension", true, true, false, false, true, false, false⟩] } : Items).contingentRule.established false ∧
    ({ items with contingents := [] } : Items).contingentRule.established ∧
    ({ items with capitalCompany := .no } : Items).receivablesRule.established false := by
  decide +kernel

/-! #### § 268 Absatz 8 -/

def payout : Payout :=
  { ctx with
    intangibles := 500000, deferredLiabilitiesIntangibles := 150000, deferredAssets := 80000, deferredLiabilities := 30000,
    fairValue := 260000, cost := 200000, deferredLiabilitiesFairValue := 18000,
    freeReserves := 450000, profitCarry := 30000, lossCarry := 20000, distribution := 100000 }

theorem distribution_needs_reserves_covering_each_blocked_amount :
    -- 350 000 + 50 000 + 42 000 = 442 000 gegenüber verfügbaren 460 000
    payout.blocked1 == 350000 ∧ payout.blocked2 == 50000 ∧ payout.blocked3 == 42000 ∧ payout.available == 460000 ∧
    payout.block.established ∧ payout.blockDeferred.established ∧ payout.blockFairValue.established ∧
    ({ payout with freeReserves := 330000 } : Payout).block.established false ∧
    ({ payout with freeReserves := 380000 } : Payout).block.established ∧
    ({ payout with freeReserves := 380000 } : Payout).blockDeferred.established false ∧
    ({ payout with freeReserves := 420000 } : Payout).blockDeferred.established ∧
    ({ payout with freeReserves := 420000 } : Payout).blockFairValue.established false ∧
    ({ payout with freeReserves := 432000 } : Payout).blockFairValue.established ∧
    ({ payout with freeReserves := 431999 } : Payout).blockFairValue.established false ∧
    ({ payout with freeReserves := 0, distribution := 0 } : Payout).blockFairValue.established ∧
    ({ payout with lossCarry := 200000 } : Payout).block.established false ∧
    ({ payout with profitCarry := 0, lossCarry := 0, freeReserves := 349999 } : Payout).block.established false ∧
    ({ payout with deferredLiabilitiesIntangibles := 500000, freeReserves := 0, profitCarry := 0, lossCarry := 0, deferredAssets := 0, fairValue := 0 } : Payout).blockFairValue.established ∧
    ({ payout with pinnedVersionApplies := .no } : Payout).block.established false := by
  decide +kernel

/-! #### §§ 271, 272, 270 -/

def part : Part :=
  { ctx with
    sharesInOther := .yes, lastingConnection := .yes, certificated := false,
    ownShares := 150000, dependentShares := 30000, accountShares := 20000, nominalCapital := some 1000000,
    targetOwnShares := 0, claimedHeld := 200000, claimedBase := 1000000, purposeRefuted := .no,
    cooperative := .no, group := { controlsB := .yes, controlsC := .yes, legalFormB := "GmbH", seatB := "Köln" } }

def partPresumedOnly : Part :=
  { part with sharesInOther := .no, lastingConnection := .no, ownShares := 100000, dependentShares := 80000, accountShares := 40000,
              claimedHeld := 220000 }

theorem participation_is_presumed_above_one_fifth_of_the_capital :
    part.participationRule.established ∧ part.certificateRule.established ∧ part.aktgRule.established ∧
    part.cooperativeRule.established false ∧ part.affiliatedRule.established ∧ part.siblingRule.established ∧
    part.held == 200000 ∧ part.base == 1000000 ∧ part.presumed == false ∧ part.presumptionRule.established false ∧
    -- genau ein Fünftel genügt nicht, mehr als ein Fünftel schon
    ({ part with ownShares := 200001, claimedHeld := 250001 } : Part).presumptionRule.established ∧
    ({ part with ownShares := 150000, dependentShares := 0, accountShares := 50000 } : Part).presumptionRule.established false ∧
    ({ part with ownShares := 150001 } : Part).presumed == true ∧
    -- Zurechnung nach dem Aktiengesetz und Berechnungsgrundlage
    partPresumedOnly.presumptionRule.established ∧ partPresumedOnly.aktgRule.established ∧ partPresumedOnly.classified ∧
    partPresumedOnly.participationRule.established false ∧
    ({ partPresumedOnly with claimedHeld := 100000 } : Part).aktgRule.established false ∧
    ({ partPresumedOnly with targetOwnShares := 100000, claimedBase := 900000 } : Part).aktgRule.established ∧
    ({ partPresumedOnly with claimedBase := 900000 } : Part).aktgRule.established false ∧
    ({ partPresumedOnly with nominalCapital := none, sumOfCapitalShares := 1000000 } : Part).presumed == true ∧
    ({ partPresumedOnly with nominalCapital := none, sumOfCapitalShares := 1000000 } : Part).aktgRule.established ∧
    ({ partPresumedOnly with purposeRefuted := .yes } : Part).classified == false ∧
    ({ partPresumedOnly with purposeRefuted := .unknown } : Part).classified ∧
    -- Verbriefung, Genossenschaft
    ({ part with certificated := true } : Part).certificateRule.established ∧
    ({ part with sharesInOther := .no } : Part).participationRule.established false ∧
    !({ part with lastingConnection := .unknown } : Part).participationRule.established ∧
    ({ part with sharesInOther := .no } : Part).certificateRule.established false ∧
    ({ part with cooperative := .yes } : Part).cooperativeRule.established ∧
    ({ partPresumedOnly with cooperative := .yes } : Part).cooperativeRule.established ∧
    ({ partPresumedOnly with cooperative := .yes } : Part).classified == false ∧
    -- verbundene Unternehmen
    ({ part with group := { part.group with controlsB := .no } } : Part).affiliatedRule.established false ∧
    ({ part with group := { part.group with controlsC := .no } } : Part).siblingRule.established false ∧
    ({ part with group := { part.group with controlsC := .no } } : Part).affiliatedRule.established ∧
    !({ part with group := { part.group with controlsC := .unknown } } : Part).siblingRule.established := by
  decide +kernel

def equity : Equity :=
  { ctx with
    nominal := 1000000, notCalled := 200000, calledUnpaid := 50000, shownCapital := 1000000,
    deductedNotCalled := 200000, deductedOpenly := true, shownCalledCapital := 800000, calledInMainColumn := true,
    shownCalledReceivable := 50000, receivableSeparate := true, receivableLabelled := true,
    ownNominal := some 10000, ownCost := 18000, ownDeducted := 10000, ownInPreColumn := true, ownDeductedOpenly := true,
    reservesOpening := 300000, reservesClosing := 292000, ancillary := 1500, ancillaryExpensed := 1500,
    sold := .yes, deductionAfterSale := 0, proceeds := 25000, offsetBefore := 8000, toReserves := 8000, toCapitalReserve := 7000,
    saleCosts := 600, saleCostsExpensed := 600,
    issueProceeds := 1300000, issueNominal := 1000000, premiumInReserve := 300000, optionProceeds := 40000, optionInReserve := 40000,
    preferencePayments := 12000, preferenceInReserve := 12000, otherPayments := 5000, otherInReserve := 5000,
    capitalReserveShown := 357000,
    profitReservesShown := 450000, formedThisYear := 100000, formedEarlier := 350000,
    legalReserve := 50000, statutoryReserve := 100000, otherProfitReserve := 300000,
    parentCarrying := 90000, parentReserveOpening := 120000, parentReserveClosing := 90000, parentReserveFromFree := 90000,
    freeReservesBefore := 300000, parentReserveAtPreparation := true, parentReserveReleased := 30000,
    profitShare := 70000, dividendReceived := 40000, dividendClaimed := 10000, participationReserveFormed := 20000,
    participationReserveBlocked := true, participationReserveOpening := 15000, participationReserveReleased := 12000, newlyReceived := 12000,
    use := .partly,
    capitalReserveOpening := 357000, capitalReserveIn := 20000, capitalReserveOut := 5000, capitalReserveClosing := 372000,
    capitalReserveAtPreparation := true,
    profitReserveOpening := 450000, profitReserveRequiredIn := 40000, profitReserveRequiredOut := 15000, profitReserveClosing := 475000 }

theorem subscribed_capital_and_own_shares_follow_the_rules_on_deduction_and_offset :
    equity.nominalRule.established ∧ equity.notCalledRule.established ∧ equity.calledCapitalRule.established ∧
    equity.calledReceivableRule.established ∧ equity.ownDeduct.established ∧ equity.ownOffset.established ∧
    equity.ancillaryRule.established ∧
    -- gezeichnetes Kapital
    ({ equity with shownCapital := 800000 } : Equity).nominalRule.established false ∧
    ({ equity with deductedOpenly := false } : Equity).notCalledRule.established false ∧
    ({ equity with deductedNotCalled := 150000 } : Equity).notCalledRule.established false ∧
    ({ equity with shownCalledCapital := 1000000 } : Equity).calledCapitalRule.established false ∧
    ({ equity with calledInMainColumn := false } : Equity).calledCapitalRule.established false ∧
    ({ equity with receivableLabelled := false } : Equity).calledReceivableRule.established false ∧
    ({ equity with shownCalledReceivable := 0 } : Equity).calledReceivableRule.established false ∧
    -- eigene Anteile
    equity.ownBasis == 10000 ∧ equity.ownDifference == 8000 ∧
    ({ equity with ownNominal := none, ownComputedValue := 12000, ownDeducted := 12000, ownCost := 18000, reservesClosing := 294000 } : Equity).ownDeduct.established ∧
    ({ equity with ownNominal := none, ownComputedValue := 12000, ownDeducted := 12000, ownCost := 18000, reservesClosing := 294000 } : Equity).ownOffset.established ∧
    ({ equity with ownDeducted := 18000 } : Equity).ownDeduct.established false ∧
    ({ equity with ownInPreColumn := false } : Equity).ownDeduct.established false ∧
    ({ equity with ownDeductedOpenly := false } : Equity).ownDeduct.established false ∧
    ({ equity with reservesClosing := 300000 } : Equity).ownOffset.established false ∧
    ({ equity with ownCost := 7000, reservesClosing := 303000 } : Equity).ownOffset.established ∧
    ({ equity with ancillaryExpensed := 0, ancillaryCapitalised := true } : Equity).ancillaryRule.established false ∧
    ({ equity with ancillaryCapitalised := true } : Equity).ancillaryRule.established false ∧
    ({ equity with capitalCompany := .no } : Equity).nominalRule.established false := by
  decide +kernel

theorem sale_of_own_shares_reserves_and_reserve_movements_follow_the_rules :
    equity.saleEnds.established ∧ equity.saleReserves.established ∧ equity.saleCapital.established ∧
    equity.saleCostsRule.established ∧ equity.capitalReserveRule.established ∧ equity.premiumRule.established ∧
    equity.optionRule.established ∧ equity.preferenceRule.established ∧ equity.otherPaymentsRule.established ∧
    equity.profitOrigin.established ∧ equity.profitKinds.established ∧ equity.parentReserve.established ∧
    equity.parentAmount.established ∧ equity.parentFree.established ∧ equity.parentRelease.established ∧
    equity.participationReserve.established ∧ equity.participationRelease.established ∧
    equity.capitalReserveMoves.established ∧ equity.profitReserveMoves.established ∧
    -- Veräußerung
    ({ equity with sold := .no } : Equity).saleEnds.established false ∧
    !({ equity with sold := .unknown } : Equity).saleReserves.established ∧
    ({ equity with deductionAfterSale := 10000 } : Equity).saleEnds.established false ∧
    ({ equity with toReserves := 15000, toCapitalReserve := 0 } : Equity).saleReserves.established false ∧
    ({ equity with toCapitalReserve := 0 } : Equity).saleCapital.established false ∧
    ({ equity with proceeds := 12000, toReserves := 2000, toCapitalReserve := 0 } : Equity).saleReserves.established ∧
    ({ equity with proceeds := 12000, toReserves := 2000, toCapitalReserve := 0 } : Equity).saleCapital.established ∧
    ({ equity with saleCostsExpensed := 0 } : Equity).saleCostsRule.established false ∧
    -- Kapitalrücklage
    ({ equity with premiumInReserve := 250000 } : Equity).premiumRule.established false ∧
    ({ equity with optionInReserve := 0 } : Equity).optionRule.established false ∧
    ({ equity with preferenceInReserve := 0 } : Equity).preferenceRule.established false ∧
    ({ equity with otherInReserve := 0 } : Equity).otherPaymentsRule.established false ∧
    ({ equity with capitalReserveShown := 400000 } : Equity).capitalReserveRule.established false ∧
    -- Gewinnrücklagen
    ({ equity with profitReservesShown := 500000, legalReserve := 100000 } : Equity).profitOrigin.established false ∧
    ({ equity with profitReservesShown := 500000, legalReserve := 100000 } : Equity).profitKinds.established ∧
    ({ equity with otherProfitReserve := 250000 } : Equity).profitKinds.established false ∧
    -- Rücklage für Anteile am herrschenden Unternehmen
    ({ equity with parentReserveClosing := 0 } : Equity).parentReserve.established false ∧
    ({ equity with parentCarrying := 0, parentReserveClosing := 0 } : Equity).parentReserve.established ∧
    ({ equity with parentReserveClosing := 80000 } : Equity).parentAmount.established false ∧
    ({ equity with parentReserveAtPreparation := false } : Equity).parentFree.established false ∧
    ({ equity with parentReserveFromFree := 400000 } : Equity).parentFree.established false ∧
    ({ equity with parentReserveReleased := 10000 } : Equity).parentRelease.established false ∧
    -- Beteiligungsrücklage
    ({ equity with participationReserveFormed := 30000 } : Equity).participationReserve.established false ∧
    ({ equity with participationReserveBlocked := false } : Equity).participationReserve.established false ∧
    ({ equity with dividendReceived := 70000, dividendClaimed := 0, participationReserveFormed := 0, participationReserveBlocked := false } : Equity).participationReserve.established ∧
    ({ equity with participationReserveReleased := 15000 } : Equity).participationRelease.established false ∧
    ({ equity with newlyReceived := 20000, participationReserveReleased := 15000 } : Equity).participationRelease.established ∧
    -- § 270
    ({ equity with capitalReserveClosing := 357000 } : Equity).capitalReserveMoves.established false ∧
    ({ equity with capitalReserveAtPreparation := false } : Equity).capitalReserveMoves.established false ∧
    ({ equity with use := .unused } : Equity).profitReserveMoves.established false ∧
    ({ equity with use := .full } : Equity).profitReserveMoves.established ∧
    ({ equity with profitReserveClosing := 450000 } : Equity).profitReserveMoves.established false := by
  decide +kernel

/-! #### § 274 und § 274a -/

def tax : Tax :=
  { ctx with
    small := .no,
    diffs := [⟨.taxable, 100000, 300, 300, .pending, .ordinary, true, false⟩,
              ⟨.deductible, 40000, 300, 300, .pending, .ordinary, true, false⟩,
              ⟨.taxable, 70000, 300, 300, .occurred, .ordinary, true, true⟩,
              ⟨.taxable, 50000, 150, 150, .pending, .minimumTaxAct, false, false⟩],
    lossUse := [10000, 10000, 0, 0, 0, 50000], lossRate := 300, lossReliefIncluded := 6000,
    gross := false, electActive := false, claimedPassive := 12000, claimedActive := 0,
    openingPassive := 10000, openingActive := 0, plExpense := 2000, plSeparate := true, plLabelled := true }

def taxActive : Tax :=
  { tax with
    diffs := [⟨.taxable, 20000, 300, 300, .pending, .ordinary, true, false⟩, ⟨.deductible, 40000, 300, 300, .pending, .ordinary, true, false⟩],
    electActive := true, claimedPassive := 0, claimedActive := 12000, openingPassive := 0, openingActive := 0, plExpense := -12000 }

def taxGross : Tax :=
  { tax with gross := true, electActive := true, claimedPassive := 30000, claimedActive := 18000, plExpense := 2000 }

theorem deferred_taxes_net_burden_and_relief_at_individual_rates_and_skip_minimum_tax_differences :
    tax.burden == 30000 ∧ tax.deductible == 12000 ∧ tax.lossRelief == 6000 ∧ tax.passiveExpected == 12000 ∧
    tax.activeExpected == 0 ∧ taxActive.activeExpected == 12000 ∧ taxActive.passiveExpected == 0 ∧
    taxGross.passiveExpected == 30000 ∧ taxGross.activeExpected == 18000 ∧
    tax.passive.established ∧ tax.active.established ∧ tax.lossRule.established ∧ tax.rateRule.established ∧
    tax.releaseRule.established ∧ tax.plRule.established ∧ tax.minTax.established ∧ tax.minDomestic.established ∧
    tax.minForeign.established ∧ tax.grossRule.established false ∧
    taxActive.passive.established ∧ taxActive.active.established ∧ taxActive.plRule.established ∧
    taxGross.grossRule.established ∧ taxGross.passive.established ∧ taxGross.active.established ∧
    ({ taxGross with claimedPassive := 12000 } : Tax).grossRule.established false ∧
    -- Ansatz und Wahlrecht
    ({ tax with claimedPassive := 30000 } : Tax).passive.established false ∧
    ({ tax with claimedPassive := 30000, small := .yes } : Tax).passive.established ∧
    !({ tax with claimedPassive := 30000, small := .unknown } : Tax).passive.established ∧
    ({ tax with claimedActive := 12000 } : Tax).active.established false ∧
    ({ taxActive with claimedActive := 10000 } : Tax).active.established false ∧
    ({ taxActive with electActive := false } : Tax).active.established false ∧
    ({ taxActive with electActive := false, claimedActive := 0 } : Tax).active.established ∧
    -- Verlustvorträge
    ({ tax with lossReliefIncluded := 21000 } : Tax).lossRule.established false ∧
    ({ tax with lossUse := [10000, 10000, 5000, 5000, 5000, 5000], lossReliefIncluded := 10500, claimedPassive := 7500 } : Tax).lossRule.established ∧
    ({ tax with lossUse := [10000, 10000, 5000, 5000, 5000, 5000], lossReliefIncluded := 12000 } : Tax).lossRule.established false ∧
    ({ tax with lossUse := [10000, 10000, 5000, 5000, 5000, 5000], lossReliefIncluded := 10500, claimedPassive := 7500 } : Tax).passive.established ∧
    -- Bewertung, Auflösung, Gewinn- und Verlustrechnung
    ({ tax with diffs := [⟨.taxable, 100000, 300, 250, .pending, .ordinary, true, false⟩] } : Tax).rateRule.established false ∧
    ({ tax with discounted := true } : Tax).rateRule.established false ∧
    ({ tax with diffs := [⟨.taxable, 70000, 300, 300, .occurred, .ordinary, true, false⟩] } : Tax).releaseRule.established false ∧
    ({ tax with diffs := [⟨.taxable, 70000, 300, 300, .pending, .ordinary, true, true⟩] } : Tax).releaseRule.established false ∧
    ({ tax with diffs := [⟨.deductible, 70000, 300, 300, .lapsed, .ordinary, true, true⟩] } : Tax).releaseRule.established ∧
    ({ tax with plExpense := 12000 } : Tax).plRule.established false ∧
    ({ tax with plSeparate := false } : Tax).plRule.established false ∧
    ({ tax with plLabelled := false } : Tax).plRule.established false ∧
    -- Mindeststeuer
    ({ tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .minimumTaxAct, true, false⟩] } : Tax).minDomestic.established false ∧
    ({ tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .minimumTaxAct, true, false⟩] } : Tax).minForeign.established ∧
    ({ tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .foreignMinimumTax, true, false⟩] } : Tax).minForeign.established false ∧
    ({ tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .foreignMinimumTax, true, false⟩] } : Tax).minTax.established false ∧
    ({ tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .foreignMinimumTax, false, false⟩] } : Tax).minForeign.established := by
  decide +kernel

def relief : Relief :=
  { ctx with small := .yes, omitted := [.receivablesExplanation, .liabilitiesExplanation, .discountItem, .deferredTaxes] }

theorem small_companies_omit_only_the_listed_provisions :
    relief.general.established ∧
    (relief.exempt smallReceivablesSource .receivablesExplanation).established ∧
    (relief.exempt smallLiabilitiesSource .liabilitiesExplanation).established ∧
    (relief.exempt smallDiscountSource .discountItem).established ∧
    (relief.exempt smallDeferredSource .deferredTaxes).established ∧
    ({ relief with omitted := [.deferredTaxes] } : Relief).general.established ∧
    (({ relief with omitted := [.deferredTaxes] } : Relief).exempt smallDiscountSource .discountItem).established false ∧
    (({ relief with omitted := [.deferredTaxes] } : Relief).exempt smallDeferredSource .deferredTaxes).established ∧
    (({ relief with omitted := [.receivablesTerm, .deferredTaxes] } : Relief).exempt smallDeferredSource .deferredTaxes).established false ∧
    ({ relief with omitted := [.receivablesTerm] } : Relief).general.established false ∧
    ({ relief with omitted := [] } : Relief).general.established false ∧
    ({ relief with small := .no } : Relief).general.established false ∧
    !({ relief with small := .unknown } : Relief).general.established ∧
    ({ relief with capitalCompany := .no } : Relief).general.established false := by
  decide +kernel

/-! #### Fälle -/

private def pgCase (id description : String) (a : Pg) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die besonderen Bilanzvorschriften für Personenhandelsgesellschaften nach § 264c; Kapitalanteile, Verluste, Einlagen und Rücklagen sind Eingaben in Euro, die Abschreibung, die Forderungsobergrenze und der Steueraufwand werden gerechnet, das Bestehen von Zahlungsverpflichtungen ist ein Beleg."]⟩

private def generalCase (id description : String) (a : General) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die allgemeinen Gliederungsgrundsätze nach § 265; Posten und Vorjahresbeträge sind Eingaben, besondere Umstände, Vergleichbarkeit, Erheblichkeit und Klarheit sind Belege."]⟩

private def itemsCase (id description : String) (a : Items) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die Vorschriften zu einzelnen Posten nach § 268 Absätze 1 und 3 bis 7; Beträge sind Eingaben in Euro, Bilanzgewinn, Fehlbetrag und Anzahlungen werden gerechnet, der größere Umfang nachträglicher Beträge und die Größenklasse sind Belege."]⟩

private def payoutCase (id description : String) (a : Payout) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft ist die Ausschüttungssperre nach § 268 Absatz 8; die gesperrten Beträge und die verbleibenden frei verfügbaren Rücklagen mit Vortrag werden aus Eingaben in Euro gerechnet."]⟩

private def partCase (id description : String) (a : Part) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Beteiligung und verbundene Unternehmen nach § 271; Anteile und Kapital sind Eingaben, die zugerechneten Anteile und die Beteiligungsvermutung ab mehr als einem Fünftel werden gerechnet, Bestimmung zur dauernden Verbindung und Beherrschung nach § 290 sind Belege."]⟩

private def equityCase (id description : String) (a : Equity) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind Eigenkapital und Rücklagenbewegungen nach §§ 270 und 272; Beträge sind Eingaben in Euro, Eingefordertes Kapital, Verrechnung mit Rücklagen, Mehrerlöse aus eigenen Anteilen und Rücklagen werden gerechnet, die Veräußerung eigener Anteile ist ein Beleg."]⟩

private def taxCase (id description : String) (a : Tax) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind latente Steuern nach § 274; Differenzen, Steuersätze in Promille und erwartete Verlustverrechnung sind Eingaben, Steuerbelastung, Steuerentlastung, Saldo und Ergebnisveränderung werden gerechnet, die Größenklasse ist ein Beleg."]⟩

private def reliefCase (id description : String) (a : Relief) : PackageCase :=
  ⟨"hgb-balance-sheet-layout-" ++ id, description, a.findings, a.atTime.tick?, [],
    ["Geprüft sind die größenabhängigen Erleichterungen nach § 274a; die Einordnung als kleine Kapitalgesellschaft ist ein Beleg, die nicht angewandten Vorschriften sind Eingaben."]⟩

def cases : List PackageCase := [
  pgCase "pg-regular" "Eine GmbH & Co. KG gliedert Eigenkapital, Gesellschafterposten und Rücklagen nach § 264c; ein Gesellschafter hat seinen Kapitalanteil aufgebraucht, ohne Zahlungsverpflichtung." pg,
  pgCase "pg-obligation" "Der Verlust übersteigt den Kapitalanteil; der Gesellschafter ist zur Zahlung verpflichtet, die Forderung steht auf der Aktivseite."
    pgGeneralObligation,
  pgCase "pg-obligation-unknown" "Ob der Gesellschafter zur Zahlung verpflichtet ist, ist nicht festgestellt."
    { pg with general := { pg.general with obligation := .unknown } },
  pgCase "pg-receivable-without-obligation" "Der übersteigende Verlust ist als Forderung ausgewiesen, obwohl keine Zahlungsverpflichtung besteht."
    { pg with general := { pg.general with shownReceivable := 50000 } },
  pgCase "pg-uncovered-misplaced" "Der nicht gedeckte Verlustanteil steht nicht am Schluss der Aktivseite."
    { pg with general := { pg.general with uncoveredAtEnd := false } },
  pgCase "pg-loss-not-written-off" "Der Verlust ist nicht vom Kapitalanteil abgeschrieben."
    { pg with general := { pg.general with shownShare := 10000 } },
  pgCase "pg-subscribed-capital" "Die Bilanz zeigt gezeichnetes Kapital anstelle der Kapitalanteile."
    { pg with equityItems := [.subscribedCapital, .reserves, .carryforward, .result] },
  pgCase "pg-limited-not-separate" "Die Einlagen der Kommanditisten stehen nicht gesondert gegenüber den Kapitalanteilen der Komplementäre."
    { pg with limitedSeparate := false },
  pgCase "pg-limited-claim-without-obligation" "Gegen den Kommanditisten ist eine Forderung aus Entnahmen ohne Einzahlungsverpflichtung ausgewiesen."
    { pg with limited := { pg.limited with obligation := .no } },
  pgCase "pg-limited-withdrawal-too-high" "Die Forderung aus der Entnahme übersteigt den Betrag, um den der Kapitalanteil unter die Einlage sinkt."
    { pg with limited := { pg.limited with shownWithdrawalReceivable := 6000 } },
  pgCase "pg-reserves-without-agreement" "Rücklagen sind ohne gesellschaftsrechtliche Vereinbarung gebildet."
    { pg with reservesShown := 50000 },
  pgCase "pg-liability-sums-missing" "Die nicht geleisteten Haftsummen fehlen im Anhang." { pg with annexUnpaid := 0 },
  pgCase "pg-private-assets" "Privatvermögen eines Gesellschafters steht in der Bilanz." { pg with privateAssets := 10000 },
  pgCase "pg-partner-tax-wrong" "Der Steueraufwand der Gesellschafter weicht vom Satz der Komplementärgesellschaft ab."
    { pg with partnerTaxAmount := 50000 },
  pgCase "pg-partner-tax-none" "Ein Steueraufwand der Gesellschafter wird nicht ausgewiesen."
    { pg with partnerTaxShown := false, partnerTaxAmount := 0 },
  pgCase "pg-holders-hidden" "Gesellschafterdarlehen sind weder gesondert ausgewiesen noch im Anhang angegeben."
    { pg with holders := [⟨"Darlehen an Gesellschafter", false, false, false, false⟩] },
  pgCase "pg-holders-exception" "Gesellschafterdarlehen sind nicht gesondert ausgewiesen; ein Ausnahmefall liegt vor."
    { pg with holders := [⟨"Darlehen an Gesellschafter", false, false, false, false⟩], holdersException := .yes },
  pgCase "pg-holders-unmarked" "Eine Verbindlichkeit gegenüber Gesellschaftern steht unter anderen Posten ohne Vermerk."
    { pg with holders := [⟨"Verbindlichkeit unter anderem Posten", false, true, true, false⟩] },
  pgCase "pg-complementary-participation" "Anteile an der Komplementärgesellschaft stehen unter den Beteiligungen."
    { pg with complementaryLine := .participation },
  pgCase "pg-complementary-other" "Anteile an der Komplementärgesellschaft stehen unter den Wertpapieren."
    { pg with complementaryLine := .other },
  pgCase "pg-counter-item-missing" "Der Ausgleichsposten für aktivierte eigene Anteile fehlt." { pg with counterItem := 0 },
  pgCase "pg-abridged" "Die Gesellschaft stellt eine verkürzte Bilanz nach dem Wahlrecht des § 266 Absatz 1 auf."
    { pg with abridged := .yes, abridgedFollowsElection := true },
  pgCase "pg-abridged-wrong" "Die verkürzte Bilanz folgt nicht der Ausübung des Wahlrechts." { pg with abridged := .yes },
  pgCase "pg-amounts-changed" "Die Eigenkapitalermittlung weicht in der verkürzten Bilanz von den Absätzen 1 bis 4 ab."
    { pg with equityAbridged := 100000 },
  pgCase "pg-not-partnership" "Die Gesellschaft fällt nicht unter § 264a Absatz 1." { pg with partnership := .no },
  generalCase "general-regular" "Die Gesellschaft behält Form und Gliederung bei und gibt alle Vorjahresbeträge an." general,
  generalCase "general-deviation" "Wegen besonderer Umstände weicht die Gliederung ab; die Abweichung ist im Anhang angegeben und begründet."
    { general with formChanged := true, specialCircumstances := .yes, annexStatesDeviation := true, annexReasonsDeviation := true },
  generalCase "general-deviation-without-reason" "Die Gliederung weicht ab, ohne dass besondere Umstände vorliegen."
    { general with formChanged := true, specialCircumstances := .no },
  generalCase "general-deviation-not-reasoned" "Die Abweichung ist im Anhang angegeben, aber nicht begründet."
    { general with formChanged := true, specialCircumstances := .yes, annexStatesDeviation := true },
  generalCase "general-prior-missing" "Zu einem Posten fehlt der Vorjahresbetrag."
    { general with lines := [⟨"Umsatzerlöse", 1000, 900, true, false⟩] },
  generalCase "general-incomparable" "Die Beträge sind nicht vergleichbar; der Anhang erläutert dies."
    { general with incomparable := .yes, annexNotesIncomparable := true, annexExplainsIncomparable := true },
  generalCase "general-incomparable-unexplained" "Die Beträge sind nicht vergleichbar; der Anhang erläutert dies nicht."
    { general with incomparable := .yes },
  generalCase "general-incomparable-unknown" "Ob die Beträge vergleichbar sind, ist nicht festgestellt." { general with incomparable := .unknown },
  generalCase "general-adjusted" "Der Vorjahresbetrag ist angepasst und im Anhang erläutert."
    { general with priorAdjusted := .yes, annexNotesAdjustment := true, annexExplainsAdjustment := true },
  generalCase "general-adjusted-unexplained" "Der Vorjahresbetrag ist angepasst, die Erläuterung fehlt."
    { general with priorAdjusted := .yes, annexNotesAdjustment := true },
  generalCase "general-multi-noted" "Eine Forderung gehört zu mehreren Posten; die Mitzugehörigkeit steht im Anhang."
    { general with multipleItems := .yes, clarityRequiresNote := .yes, noteInAnnex := true },
  generalCase "general-multi-missing" "Die Mitzugehörigkeit ist trotz Erforderlichkeit nicht vermerkt."
    { general with multipleItems := .yes, clarityRequiresNote := .yes },
  generalCase "general-branches" "Bei zwei Geschäftszweigen ist die Gliederung ergänzt und im Anhang begründet."
    { general with branchLayouts := 2, mainLayoutApplied := true, supplementedLayouts := 1, supplementInAnnex := true, supplementReasoned := true },
  generalCase "general-branches-unsupplemented" "Bei zwei Geschäftszweigen fehlt die ergänzende Gliederung." { general with branchLayouts := 2 },
  generalCase "general-branches-no-reason" "Die ergänzte Gliederung ist im Anhang nicht begründet."
    { general with branchLayouts := 2, mainLayoutApplied := true, supplementedLayouts := 1 },
  generalCase "general-subdivision" "Die Posten sind weiter untergliedert, die vorgeschriebene Gliederung bleibt beachtet."
    { general with subdivided := true, prescribedKept := true },
  generalCase "general-subdivision-broken" "Die Untergliederung verletzt die vorgeschriebene Gliederung."
    { general with subdivided := true, prescribedKept := false },
  generalCase "general-new-item" "Ein neuer Posten füllt eine Lücke der vorgeschriebenen Gliederung."
    { general with newItems := true, coveredByPrescribed := .no },
  generalCase "general-new-item-covered" "Ein neuer Posten gibt den Inhalt eines vorgeschriebenen Postens wieder."
    { general with newItems := true, coveredByPrescribed := .yes },
  generalCase "general-arabic-changed" "Besonderheiten verlangen eine Änderung eines arabisch nummerierten Postens."
    { general with particularitiesRequireChange := .yes, arabicChanged := true },
  generalCase "general-arabic-unchanged" "Besonderheiten verlangen eine Änderung, die Gliederung bleibt aber unverändert."
    { general with particularitiesRequireChange := .yes },
  generalCase "general-roman-changed" "Zugleich ist ein römisch nummerierter Posten geändert."
    { general with particularitiesRequireChange := .yes, arabicChanged := true, otherItemsChanged := true },
  generalCase "general-combine-immaterial" "Unerhebliche Posten sind zusammengefasst." { general with combined := true, immaterial := .yes },
  generalCase "general-combine-clarity" "Die Zusammenfassung vergrößert die Klarheit und ist im Anhang aufgeschlüsselt." generalClarity,
  generalCase "general-combine-clarity-unlisted" "Die Zusammenfassung ist im Anhang nicht aufgeschlüsselt."
    { generalClarity with annexSeparate := false },
  generalCase "general-combine-formblatt" "Ein Formblatt ist vorgeschrieben, die Posten sind dennoch zusammengefasst."
    { general with combined := true, immaterial := .yes, formblattPrescribed := .yes },
  generalCase "general-empty-with-prior" "Ein Posten ohne Betrag ist weggelassen, obwohl das Vorjahr einen Betrag zeigte."
    { general with lines := [⟨"Rückstellungen für Pensionen", 0, 5000, false, false⟩] },
  itemsCase "items-regular" "Eine Gesellschaft stellt die Bilanz unter teilweiser Ergebnisverwendung auf und vermerkt alle Restlaufzeiten." items,
  itemsCase "items-unused" "Die Bilanz berücksichtigt die Ergebnisverwendung nicht." { items with use := .unused },
  itemsCase "items-full" "Die Bilanz berücksichtigt die vollständige Verwendung; Ausschüttung und Rücklagen verbrauchen das Ergebnis."
    { items with use := .full, distribution := 80000 },
  itemsCase "items-profit-wrong" "Der Bilanzgewinn weicht von Ergebnis, Vortrag und Rücklagenbewegungen ab." { items with balanceProfit := 90000 },
  itemsCase "items-carry-annex" "Der Vortrag steht nur im Anhang." { items with carryInBalance := false, carryInAnnex := true },
  itemsCase "items-carry-missing" "Der Vortrag ist weder in der Bilanz noch im Anhang angegeben." { items with carryInBalance := false },
  itemsCase "items-deficit" "Das Eigenkapital ist aufgebraucht; der Fehlbetrag steht richtig am Schluss der Aktivseite." itemsDeficit,
  itemsCase "items-deficit-misplaced" "Der Fehlbetrag steht nicht am Schluss der Aktivseite." { itemsDeficit with deficitLast := false },
  itemsCase "items-deficit-wrong" "Der Fehlbetrag ist zu niedrig angegeben." { itemsDeficit with shownDeficit := 100000 },
  itemsCase "items-receivables-unnoted" "Der Betrag mit Restlaufzeit über einem Jahr ist nicht vermerkt."
    { items with receivables := [⟨"Forderungen", 120000, none⟩] },
  itemsCase "items-liabilities-unnoted" "Der Betrag der Verbindlichkeiten mit Restlaufzeit über einem Jahr fehlt."
    { items with liabilities := [⟨"Verbindlichkeiten", 50000, 300000, some 50000, none⟩] },
  itemsCase "items-after-date" "Größere nach dem Stichtag entstehende Vermögensgegenstände sind im Anhang erläutert."
    { items with afterDateAssets := 80000, afterDateAssetsLarge := .yes, afterDateAssetsExplained := true },
  itemsCase "items-after-date-unexplained" "Größere nach dem Stichtag entstehende Vermögensgegenstände sind nicht erläutert."
    { items with afterDateAssets := 80000, afterDateAssetsLarge := .yes },
  itemsCase "items-after-date-small-company" "Die kleine Gesellschaft erläutert nachträgliche Vermögensgegenstände nicht."
    { items with afterDateAssets := 80000, afterDateAssetsLarge := .yes, small := .yes },
  itemsCase "items-after-date-liabilities" "Größere nach dem Stichtag entstehende Verbindlichkeiten sind im Anhang erläutert."
    { items with afterDateLiabilities := 90000, afterDateLiabilitiesLarge := .yes, afterDateLiabilitiesExplained := true },
  itemsCase "items-after-date-liabilities-unexplained" "Größere nach dem Stichtag entstehende Verbindlichkeiten sind nicht erläutert."
    { items with afterDateLiabilities := 90000, afterDateLiabilitiesLarge := .yes },
  itemsCase "items-advances-wrong" "Erhaltene Anzahlungen sind weder abgesetzt noch vollständig ausgewiesen." { items with advancesShown := 40000 },
  itemsCase "items-advances-gross" "Die erhaltenen Anzahlungen stehen unverkürzt unter den Verbindlichkeiten."
    { items with advancesDeducted := 0, advancesDeductedOpenly := false, advancesShown := 40000 },
  itemsCase "items-discount-annex" "Der Unterschiedsbetrag steht im Anhang."
    { items with discountSeparate := false, discountInAnnex := true },
  itemsCase "items-discount-hidden" "Der Unterschiedsbetrag ist weder ausgewiesen noch angegeben." { items with discountSeparate := false },
  itemsCase "items-discount-small-company" "Die kleine Gesellschaft gibt den Unterschiedsbetrag nicht an."
    { items with discountSeparate := false, small := .yes },
  itemsCase "items-contingent-not-in-annex" "Eine Bürgschaft steht nicht im Anhang."
    { items with contingents := [⟨"Bürgschaft", false, true, false, false, false, false, false⟩] },
  itemsCase "items-contingent-security-missing" "Die gewährten Sicherheiten sind nicht angegeben."
    { items with contingents := [⟨"Grundschuld", true, true, true, false, false, false, false⟩] },
  itemsCase "items-contingent-pension-unmarked" "Die Altersversorgungsverpflichtung ist nicht gesondert vermerkt."
    { items with contingents := [⟨"Pension", true, true, false, false, true, false, false⟩] },
  itemsCase "items-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." { items with capitalCompany := .no },
  payoutCase "payout-regular" "Die verbleibenden Rücklagen decken alle gesperrten Beträge." payout,
  payoutCase "payout-intangibles-uncovered" "Die Rücklagen decken nicht einmal die selbst geschaffenen immateriellen Vermögensgegenstände."
    { payout with freeReserves := 330000 },
  payoutCase "payout-deferred-uncovered" "Die Rücklagen decken die immateriellen Werte, aber nicht den Überhang aktiver latenter Steuern."
    { payout with freeReserves := 380000 },
  payoutCase "payout-fair-value-uncovered" "Die Rücklagen decken den Zeitwertüberhang des Deckungsvermögens nicht."
    { payout with freeReserves := 420000 },
  payoutCase "payout-boundary" "Die verbleibenden Rücklagen decken die gesperrten Beträge genau." { payout with freeReserves := 432000 },
  payoutCase "payout-no-distribution" "Es wird nichts ausgeschüttet." { payout with freeReserves := 0, distribution := 0 },
  payoutCase "payout-loss-carry" "Ein hoher Verlustvortrag mindert die verfügbaren Mittel." { payout with lossCarry := 200000 },
  partCase "part-participation" "Eine Gesellschaft hält Anteile, um dem Geschäftsbetrieb durch dauernde Verbindung zu dienen." part,
  partCase "part-presumed" "Die Gesellschaft hält mit Zurechnungen mehr als ein Fünftel des Nennkapitals." partPresumedOnly,
  partCase "part-boundary" "Die Anteile erreichen mit Zurechnungen genau ein Fünftel."
    { part with sharesInOther := .no, lastingConnection := .no, ownShares := 150000, dependentShares := 0, accountShares := 50000, claimedHeld := 200000 },
  partCase "part-refuted" "Die Vermutung ist widerlegt, weil die Anteile keiner dauernden Verbindung dienen."
    { partPresumedOnly with purposeRefuted := .yes },
  partCase "part-own-shares" "Das Zielunternehmen hält eigene Anteile; die Bezugsgröße ist gemindert."
    { partPresumedOnly with targetOwnShares := 100000, claimedBase := 900000 },
  partCase "part-aktg-wrong" "Die zugerechneten Anteile sind zu niedrig angesetzt." { partPresumedOnly with claimedHeld := 100000 },
  partCase "part-certificated" "Die Anteile sind in Wertpapieren verbrieft." { part with certificated := true },
  partCase "part-no-lasting-connection" "Es ist nicht festgestellt, ob die Anteile einer dauernden Verbindung dienen."
    { part with lastingConnection := .unknown },
  partCase "part-cooperative" "Die Gesellschaft ist Mitglied einer eingetragenen Genossenschaft."
    { partPresumedOnly with cooperative := .yes },
  partCase "part-not-affiliated" "Das Mutterunternehmen beherrscht das erste Unternehmen nicht." { part with group := { part.group with controlsB := .no } },
  partCase "part-one-sister" "Nur eines der beiden Unternehmen wird beherrscht." { part with group := { part.group with controlsC := .no } },
  partCase "part-sister-unknown" "Ob das zweite Unternehmen beherrscht wird, ist nicht festgestellt."
    { part with group := { part.group with controlsC := .unknown } },
  equityCase "equity-regular" "Eine Gesellschaft weist Kapital, eigene Anteile und Rücklagen vollständig richtig aus." equity,
  equityCase "equity-uncalled-hidden" "Die nicht eingeforderten Einlagen sind nicht offen abgesetzt." { equity with deductedOpenly := false },
  equityCase "equity-called-column" "Das eingeforderte Kapital steht nicht in der Hauptspalte." { equity with calledInMainColumn := false },
  equityCase "equity-receivable-unlabelled" "Die eingeforderte Einlage ist nicht entsprechend bezeichnet." { equity with receivableLabelled := false },
  equityCase "equity-own-computed" "Die eigenen Anteile haben keinen Nennbetrag; der rechnerische Wert wird abgesetzt."
    { equity with ownNominal := none, ownComputedValue := 12000, ownDeducted := 12000, ownCost := 18000, reservesClosing := 294000 },
  equityCase "equity-own-column" "Die eigenen Anteile stehen nicht in der Vorspalte." { equity with ownInPreColumn := false },
  equityCase "equity-offset-missing" "Der Unterschiedsbetrag ist nicht mit den Rücklagen verrechnet." { equity with reservesClosing := 300000 },
  equityCase "equity-offset-gain" "Die Anschaffungskosten liegen unter dem Nennbetrag."
    { equity with ownCost := 7000, reservesClosing := 303000 },
  equityCase "equity-ancillary-capitalised" "Die Anschaffungsnebenkosten sind aktiviert." { equity with ancillaryExpensed := 0, ancillaryCapitalised := true },
  equityCase "equity-not-sold" "Die eigenen Anteile sind noch nicht veräußert." { equity with sold := .no },
  equityCase "equity-sold-unknown" "Ob die eigenen Anteile veräußert sind, ist nicht festgestellt." { equity with sold := .unknown },
  equityCase "equity-deduction-continues" "Der Abzug besteht nach der Veräußerung fort." { equity with deductionAfterSale := 10000 },
  equityCase "equity-sale-all-to-reserves" "Der Mehrerlös ist vollständig in die Rücklagen gestellt." { equity with toReserves := 15000, toCapitalReserve := 0 },
  equityCase "equity-sale-below-offset" "Der Mehrerlös liegt unter dem verrechneten Betrag."
    { equity with proceeds := 12000, toReserves := 2000, toCapitalReserve := 0 },
  equityCase "equity-premium-short" "Das Aufgeld ist nur teilweise in die Kapitalrücklage gestellt." { equity with premiumInReserve := 250000 },
  equityCase "equity-capital-reserve-sum" "Die Kapitalrücklage weicht von der Summe der vier Beträge ab." { equity with capitalReserveShown := 400000 },
  equityCase "equity-profit-reserve-origin" "Gewinnrücklagen übersteigen die aus dem Ergebnis gebildeten Beträge."
    { equity with profitReservesShown := 500000, legalReserve := 100000 },
  equityCase "equity-profit-kinds" "Die Gewinnrücklagen enthalten einen Betrag anderer Art." { equity with otherProfitReserve := 250000 },
  equityCase "equity-parent-none" "Es sind keine Anteile am herrschenden Unternehmen aktiviert."
    { equity with parentCarrying := 0, parentReserveClosing := 0 },
  equityCase "equity-parent-missing" "Für aktivierte Anteile am herrschenden Unternehmen ist keine Rücklage gebildet." { equity with parentReserveClosing := 0 },
  equityCase "equity-parent-too-low" "Die Rücklage liegt unter dem angesetzten Betrag." { equity with parentReserveClosing := 80000 },
  equityCase "equity-parent-late" "Die Rücklage ist nicht bei der Aufstellung gebildet." { equity with parentReserveAtPreparation := false },
  equityCase "equity-parent-not-released" "Die Rücklage ist nach der Abwertung nicht vollständig aufgelöst." { equity with parentReserveReleased := 10000 },
  equityCase "equity-participation-reserve-low" "Die Beteiligungsrücklage ist zu niedrig." { equity with participationReserveFormed := 10000 },
  equityCase "equity-participation-reserve-open" "Die Beteiligungsrücklage ist nicht gegen Ausschüttung gesperrt." { equity with participationReserveBlocked := false },
  equityCase "equity-participation-no-reserve" "Der Ergebnisanteil ist vollständig als Dividende eingegangen."
    { equity with dividendReceived := 70000, dividendClaimed := 0, participationReserveFormed := 0, participationReserveBlocked := false },
  equityCase "equity-participation-not-released" "Die Beteiligungsrücklage ist trotz Vereinnahmung nicht aufgelöst."
    { equity with participationReserveReleased := 0 },
  equityCase "equity-capital-reserve-late" "Die Kapitalrücklage wird erst nach der Aufstellung bewegt." { equity with capitalReserveAtPreparation := false },
  equityCase "equity-profit-reserve-unused" "Die Bilanz berücksichtigt die Verwendung nicht." { equity with use := .unused },
  equityCase "equity-profit-reserve-full" "Die vollständige Verwendung berücksichtigt die vorgeschriebenen Einstellungen." { equity with use := .full },
  taxCase "tax-regular" "Eine Gesellschaft setzt passive latente Steuern saldiert an und berücksichtigt keine Mindeststeuerdifferenzen." tax,
  taxCase "tax-active" "Die Steuerentlastung überwiegt; die Gesellschaft übt das Wahlrecht aus." taxActive,
  taxCase "tax-active-not-elected" "Die Steuerentlastung überwiegt; das Wahlrecht wird nicht ausgeübt."
    { taxActive with electActive := false, claimedActive := 0 },
  taxCase "tax-gross" "Die Gesellschaft setzt Belastung und Entlastung unverrechnet an." taxGross,
  taxCase "tax-gross-wrong" "Die unverrechnete Belastung ist falsch angesetzt." { taxGross with claimedPassive := 12000 },
  taxCase "tax-too-high" "Die passiven latenten Steuern sind ohne Verrechnung angesetzt." { tax with claimedPassive := 30000 },
  taxCase "tax-small-company" "Eine kleine Gesellschaft setzt keine richtigen latenten Steuern an." { tax with claimedPassive := 30000, small := .yes },
  taxCase "tax-size-unknown" "Ob die Gesellschaft klein ist, ist nicht festgestellt." { tax with claimedPassive := 30000, small := .unknown },
  taxCase "tax-active-without-election" "Aktive latente Steuern sind ohne Wahlrecht angesetzt." { tax with claimedActive := 12000 },
  taxCase "tax-loss-beyond-five-years" "Verlustvorträge sind über fünf Jahre hinaus berücksichtigt." { tax with lossReliefIncluded := 21000 },
  taxCase "tax-loss-within-five-years" "Erwartete Verlustverrechnung verteilt sich auf sechs Jahre."
    { tax with lossUse := [10000, 10000, 5000, 5000, 5000, 5000], lossReliefIncluded := 10500, claimedPassive := 7500 },
  taxCase "tax-rate-wrong" "Es ist ein anderer als der individuelle Steuersatz angesetzt."
    { tax with diffs := [⟨.taxable, 100000, 300, 250, .pending, .ordinary, true, false⟩] },
  taxCase "tax-discounted" "Die latenten Steuern sind abgezinst." { tax with discounted := true },
  taxCase "tax-not-released" "Eingetretene Steuerbelastung ist nicht aufgelöst."
    { tax with diffs := [⟨.taxable, 70000, 300, 300, .occurred, .ordinary, true, false⟩] },
  taxCase "tax-released-early" "Ein noch erwarteter Posten ist bereits aufgelöst."
    { tax with diffs := [⟨.taxable, 70000, 300, 300, .pending, .ordinary, true, true⟩] },
  taxCase "tax-lapsed" "Mit der Entlastung ist nicht mehr zu rechnen; der Posten ist aufgelöst."
    { tax with diffs := [⟨.deductible, 70000, 300, 300, .lapsed, .ordinary, true, true⟩] },
  taxCase "tax-pl-wrong" "Der Steueraufwand in der Gewinn- und Verlustrechnung weicht von der Veränderung ab." { tax with plExpense := 12000 },
  taxCase "tax-pl-not-separate" "Der Aufwand steht nicht gesondert." { tax with plSeparate := false },
  taxCase "tax-min-domestic" "Differenzen aus dem Mindeststeuergesetz sind berücksichtigt."
    { tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .minimumTaxAct, true, false⟩] },
  taxCase "tax-min-foreign" "Differenzen aus einem ausländischen Mindeststeuergesetz sind berücksichtigt."
    { tax with diffs := [⟨.taxable, 50000, 150, 150, .pending, .foreignMinimumTax, true, false⟩] },
  reliefCase "relief-small" "Eine kleine Gesellschaft wendet die vier Vorschriften nicht an." relief,
  reliefCase "relief-one" "Die kleine Gesellschaft lässt nur die latenten Steuern weg." { relief with omitted := [.deferredTaxes] },
  reliefCase "relief-too-much" "Die kleine Gesellschaft lässt auch die Restlaufzeitangabe der Forderungen weg."
    { relief with omitted := [.receivablesTerm, .deferredTaxes] },
  reliefCase "relief-nothing-omitted" "Die kleine Gesellschaft wendet alle Vorschriften an." { relief with omitted := [] },
  reliefCase "relief-not-small" "Die Gesellschaft ist nicht klein." { relief with small := .no },
  reliefCase "relief-size-unknown" "Ob die Gesellschaft klein ist, ist nicht festgestellt." { relief with small := .unknown },
  reliefCase "relief-not-corporation" "Die Gesellschaft ist keine Kapitalgesellschaft." { relief with capitalCompany := .no }
]

end Examples

def package : Package :=
  ⟨"balance-sheet-layout", "Gliederung der Bilanz und Posten nach §§ 264c, 265 und 268–274a HGB", Examples.cases⟩

end GermanLegalLean.HGB.BalanceSheetLayout
