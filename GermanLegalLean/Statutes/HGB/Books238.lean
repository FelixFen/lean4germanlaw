import GermanLegalLean.Statutes.HGB.CommercialFirm

namespace GermanLegalLean.HGB.Books238

open BGB.AvoidanceGrounds (Observation)

abbrev dutySource := "hgb.238.1.1.keep-proper-books"
abbrev overviewSource := "hgb.238.1.2.expert-overview-within-reasonable-time"
abbrev traceSource := "hgb.238.1.3.trace-business-transactions"
abbrev lettersSource := "hgb.238.2.1.keep-faithful-outgoing-business-letters"

structure Merchant where
  operation : CommercialBusiness.Assessment
  status : CommercialFirm.MerchantBasis
  exemptUnder241a : Evidence
  deriving Repr

def Merchant.assessment (m : Merchant) : CompanyRegister.Assessment :=
  ⟨m.operation.business.operator,m.operation.atTime,m.operation.pinnedVersionApplies⟩

def Merchant.inScope (m : Merchant) (source : String) : Guard := .all [
  m.operation.identityScope source,
  m.status.establishes m.operation source,
  .deny (.fact "Der Kaufmann erfüllt die Befreiungsvoraussetzungen nach § 241a HGB" m.exemptUnder241a [source])]

structure Books where
  businessId : String
  booksMaintained : Evidence
  commercialTransactionsDiscernible : Evidence
  assetsAndLiabilitiesDiscernible : Evidence
  properBookkeeping : Evidence
  qualifiedReviewerCanUnderstandTransactions : Evidence
  qualifiedReviewerCanUnderstandFinancialPosition : Evidence
  achievableInReasonableTime : Evidence
  deriving Repr

def Books.scope (b : Books) (m : Merchant) (source : String) : Guard := .all [
  m.inScope source,
  .check "Die Aufzeichnungen betreffen den bezeichneten Betrieb" (b.businessId == m.operation.business.id)]

def Books.complies (b : Books) (m : Merchant) : Guard := .all [
  b.scope m dutySource,
  .fact "Für den Betrieb werden Bücher geführt" b.booksMaintained [dutySource],
  .fact "Die Handelsgeschäfte sind in den Büchern ersichtlich" b.commercialTransactionsDiscernible [dutySource],
  .fact "Die Vermögenslage ist in den Büchern ersichtlich" b.assetsAndLiabilitiesDiscernible [dutySource],
  .fact "Die Buchführung entspricht den Grundsätzen ordnungsmäßiger Buchführung" b.properBookkeeping [dutySource]]

def Books.expertOverview (b : Books) (m : Merchant) : Guard := .all [
  b.scope m overviewSource,
  .fact "Ein sachverständiger Dritter kann die Geschäftsvorfälle überblicken"
    b.qualifiedReviewerCanUnderstandTransactions [overviewSource],
  .fact "Ein sachverständiger Dritter kann die wirtschaftliche Lage überblicken"
    b.qualifiedReviewerCanUnderstandFinancialPosition [overviewSource],
  .fact "Der Überblick ist in angemessener Zeit möglich" b.achievableInReasonableTime [overviewSource]]

structure TransactionTrace where
  transactionId : String
  businessId : String
  originTraceable : Evidence
  processingTraceable : Evidence
  deriving Repr

def TransactionTrace.complies (t : TransactionTrace) (m : Merchant) : Guard := .all [
  m.inScope traceSource,
  .check "Der Geschäftsvorfall ist bestimmt und gehört zum untersuchten Betrieb"
    (!t.transactionId.isEmpty && t.businessId == m.operation.business.id),
  .fact "Die Entstehung des Geschäftsvorfalls ist nachvollziehbar" t.originTraceable [traceSource],
  .fact "Die Abwicklung des Geschäftsvorfalls ist nachvollziehbar" t.processingTraceable [traceSource]]

structure Letter where
  letterId : String
  sentForBusiness : String
  concernsCommercialTransaction : Evidence
  dispatched : Observation
  reproductionKept : Evidence
  reproducesOriginalWording : Evidence
  deriving Repr

def Letter.copyOwed (l : Letter) (m : Merchant) : Guard := .all [
  m.inScope lettersSource,
  .check "Der bezeichnete Handelsbrief wurde für diesen Betrieb abgegeben"
    (!l.letterId.isEmpty && l.sentForBusiness == m.operation.business.id),
  .fact "Das Schreiben betrifft ein Handelsgeschäft" l.concernsCommercialTransaction [lettersSource],
  l.dispatched.seen m.operation.atTime "Der Handelsbrief wurde abgesandt" [lettersSource]]

def Letter.retentionComplies (l : Letter) (m : Merchant) : Guard := .all [
  l.copyOwed m,
  .fact "Eine Wiedergabe des abgesandten Handelsbriefs wurde zurückbehalten" l.reproductionKept [lettersSource],
  .fact "Der Wortlaut der Wiedergabe stimmt mit der Urschrift überein" l.reproducesOriginalWording [lettersSource]]

end GermanLegalLean.HGB.Books238
