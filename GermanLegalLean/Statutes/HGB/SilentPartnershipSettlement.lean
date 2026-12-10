import GermanLegalLean.Statutes.HGB.SilentPartnership

namespace GermanLegalLean.HGB.SilentPartnershipSettlement

open BGB.AvoidanceGrounds (Moment Observation)

abbrev settlementSource := "hgb.235.1.1.proprietor-must-settle-after-dissolution"
abbrev creditSource := "hgb.235.1.1.settlement-credit-payable-in-money"
abbrev windingUpSource := "hgb.235.2.1.proprietor-winds-up-pending-deals"
abbrev participationSource := "hgb.235.2.2.participation-in-pending-deal-results"
abbrev accountsSource := "hgb.235.3.1.year-end-accounts-on-completed-deals"
abbrev annualPaymentSource := "hgb.235.3.1.year-end-payment-of-amount-due"
abbrev informationSource := "hgb.235.3.1.year-end-status-of-pending-deals"

structure Review where
  participation : SilentPartnership.Participation
  asOf : Moment
  dissolution : Observation
  statutorySettlementApplies : Evidence
  deriving Repr

def Review.assessment (r : Review) : CompanyRegister.Assessment :=
  { r.participation.assessment with asOf := r.asOf }

def Review.afterDissolution (r : Review) (source : String) : Guard := .all [
  r.participation.inScope source,
  r.dissolution.seen r.asOf "Die stille Gesellschaft ist wirksam aufgelöst" [source],
  match r.dissolution.when? with
  | some dissolved => .check "Die festgestellte stille Beteiligung liegt bei oder vor Auflösung"
      (r.participation.operation.atTime.noLaterThan dissolved)
  | none => .fact "Zeitliche Zuordnung von Beteiligung und Auflösung" .unknown [source],
  .fact "Für diesen Vorgang gilt die gesetzliche Auseinandersetzung nach § 235 HGB"
    r.statutorySettlementApplies [source]]

def Review.settlementRequired (r : Review) : Guard :=
  r.afterDissolution settlementSource

structure FinalBalance where
  overallAccount : Observation
  otherGroundForMaturity : Evidence
  creditCents : Option Int
  deriving Repr

def FinalBalance.creditPayableInMoney (b : FinalBalance) (r : Review) : Guard := .all [
  r.settlementRequired,
  .any [
    .all [
      b.overallAccount.seen r.asOf "Die ordnungsgemäße Gesamtauseinandersetzung ist abgerechnet" [creditSource],
      match r.dissolution.when?, b.overallAccount.when? with
      | some dissolved, some accounted => .check "Die Gesamtabrechnung liegt bei oder nach der Auflösung"
          (dissolved.noLaterThan accounted)
      | _, _ => .fact "Zeitliche Zuordnung der Gesamtabrechnung" .unknown [creditSource]],
    .fact "Ein anderer Rechtsgrund macht den Zahlungsanspruch ohne die Gesamtabrechnung fällig"
      b.otherGroundForMaturity [creditSource]],
  match b.creditCents with
  | some amount => .check "Aus der Gesamtauseinandersetzung verbleibt ein Guthaben" (amount > 0)
  | none => .fact "Höhe des abzurechnenden Guthabens" .unknown [creditSource]]

structure PendingDeal where
  id : String
  trade : SilentPartnership.Transaction
  completed : Observation
  usesApplicableParticipationRules : Evidence
  deriving Repr

def PendingDeal.pendingAtDissolution (d : PendingDeal) (r : Review) : Guard := .all [
  r.afterDissolution windingUpSource,
  .check "Das abzuwickelnde Geschäft ist bestimmt" (!d.id.isEmpty),
  match r.dissolution.when? with
  | some dissolved =>
    let historical := { r.participation with operation := { r.participation.operation with atTime := dissolved } }
    .all [
      d.trade.proprietorAloneThroughBusiness historical,
      .check "Der Vertragspartner des Betriebsgeschäfts ist ein Dritter" (d.trade.counterparty != r.participation.partner),
      .deny (d.completed.seen dissolved "Das Geschäft war bei Auflösung bereits abgewickelt" [windingUpSource])]
  | none => .fact "Ob das Geschäft bei Auflösung schwebte, ist ungeklärt" .unknown [windingUpSource]]

def PendingDeal.windingUpRequired (d : PendingDeal) (r : Review) : Guard :=
  d.pendingAtDissolution r

def PendingDeal.stillSharesInResult (d : PendingDeal) (r : Review) : Guard := .all [
  d.pendingAtDissolution r,
  .fact "Für dieses Geschäft gilt die Beteiligung des stillen Gesellschafters am Ergebnis nach den maßgeblichen Gewinn- und Verlustregeln"
    d.usesApplicableParticipationRules [participationSource]]

/-- Beim ersten Geschäftsjahresschluss seit der Auflösung beginnt der Zeitraum
    mit der Auflösung und `previousClose` ist `none`. Andernfalls ist das
    vorherige Ende des Geschäftsjahrs anzugeben. -/
structure FiscalClose where
  previousClose : Option Moment
  close : Moment
  endsBusinessYear : Evidence
  distributionCents : Option Int
  deriving Repr

def FiscalClose.afterDissolution (f : FiscalClose) (r : Review) (source : String) : Guard := .all [
  r.afterDissolution source,
  .fact "Der Stichtag ist das Ende des bezeichneten Geschäftsjahrs" f.endsBusinessYear [source],
  .check "Der Geschäftsjahresschluss ist erreicht" (f.close.noLaterThan r.asOf),
  match r.dissolution.when? with
  | some dissolved => .check "Der Geschäftsjahresschluss liegt bei oder nach der Auflösung"
      (dissolved.noLaterThan f.close)
  | none => .fact "Zeitliche Zuordnung des Geschäftsjahrs zur Auflösung" .unknown [source],
  match f.previousClose with
  | some prior => .check "Der vorangehende Geschäftsjahresschluss liegt vor dem geprüften Schluss"
      (!f.close.noLaterThan prior)
  | none => .top]

def PendingDeal.completedInSpan (d : PendingDeal) (f : FiscalClose) : Guard := .all [
  d.completed.seen f.close "Geschäft ist bis zum Geschäftsjahresschluss beendet" [accountsSource],
  match f.previousClose with
  | some prior => .deny (d.completed.seen prior
      "Geschäft war bereits bei vorangegangenem Geschäftsjahresschluss beendet" [accountsSource])
  | none => .top]

def PendingDeal.accountsMayBeDemanded (d : PendingDeal) (r : Review) (f : FiscalClose) : Guard :=
  .all [f.afterDissolution r accountsSource, d.pendingAtDissolution r, d.completedInSpan f]

def FiscalClose.paymentMayBeDemanded (f : FiscalClose) (r : Review) (deals : List PendingDeal) : Guard := .all [
  f.afterDissolution r annualPaymentSource,
  .any (deals.map (·.accountsMayBeDemanded r f)),
  match f.distributionCents with
  | some amount => .check "Für die im Geschäftsjahr beendigten schwebenden Geschäfte gebührt ein positiver Betrag"
      (amount > 0)
  | none => .fact "Der aus den im Geschäftsjahr beendigten schwebenden Geschäften gebührende Betrag ist noch nicht ermittelt"
      .unknown [annualPaymentSource]]

def PendingDeal.informationMayBeDemanded (d : PendingDeal) (r : Review) (f : FiscalClose) : Guard := .all [
  f.afterDissolution r informationSource,
  d.pendingAtDissolution r,
  .deny (d.completed.seen f.close "Das Geschäft war bei diesem Geschäftsjahresschluss bereits beendet"
    [informationSource])]

end GermanLegalLean.HGB.SilentPartnershipSettlement
