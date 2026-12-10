import GermanLegalLean.Statutes.HGB.CommercialSale
import GermanLegalLean.Statutes.BGB.SelfHelpSale

namespace GermanLegalLean.HGB.SelfHelpSale

open BGB.AvoidanceGrounds (Moment Observation)

abbrev depositSource := "hgb.373.1.1.deposit-at-buyers-risk-and-expense"
abbrev auctionSource := "hgb.373.2.1.public-auction-after-warning"
abbrev privateSource := "hgb.373.2.1.sale-at-current-price-through-qualified-person"
abbrev dangerSource := "hgb.373.2.2.perishable-goods-in-danger-excuse-warning"
abbrev impracticalWarningSource := "hgb.373.2.2.other-impracticability-excuses-warning"
abbrev accountSource := "hgb.373.3.1.sale-for-defaulting-buyers-account"
abbrev biddingSource := "hgb.373.4.1.seller-and-buyer-may-bid"
abbrev priorNoticeSource := "hgb.373.5.1.information-before-public-auction"
abbrev completionNoticeSource := "hgb.373.5.1.prompt-notice-of-completed-sale"
abbrev damageSource := "hgb.373.5.2.damages-for-omitted-notice"
abbrev impracticalNoticeSource := "hgb.373.5.3.impracticable-notices-may-be-omitted"

inductive BuyerDefault where
  | assessed (coversThisAcceptanceAtAct : Evidence)
  | calculated (file : BGB.CreditorDefault.Facts)
  deriving Repr

def BuyerDefault.active (b : BuyerDefault) (r : CommercialSale.Review) (item : String)
    (actionAt : Moment) (source : String) : Guard := .all [
  .check "Ware und maßgeblicher Zeitpunkt sind bezeichnet" (!item.isEmpty && actionAt.noLaterThan r.assessment.asOf),
  match b with
  | .assessed e =>
    .fact "Der Käufer befindet sich bei dieser Ware und zu diesem Zeitpunkt im Annahmeverzug"
      e [source, BGB.CreditorDefault.entrySource]
  | .calculated file =>
    match actionAt.tick?, r.assessment.asOf.tick? with
    | some action, some cutoff => .all [
      .check "Annahmeverzugsakte betrifft denselben Kauf, die Ware und dieselben Parteien"
        (file.key.obligation == r.id && file.key.item == item && file.key.creditor == r.buyer &&
          file.key.debtor == r.seller && file.asOf == cutoff),
      file.activeGuard action]
    | _, _ => .fact "Zeitlicher Abgleich mit der Annahmeverzugsakte ist nicht möglich" .unknown [source]]

inductive Depository where
  | publicWarehouse (qualified : Evidence)
  | otherSafePlace (safety : Evidence)
  | unresolved
  deriving Repr

def Depository.eligible : Depository → Guard
  | .publicWarehouse e => .fact "Die Ware wird in einem öffentlichen Lagerhaus hinterlegt" e [depositSource]
  | .otherSafePlace e => .fact "Die sonstige Hinterlegung ist für diese Ware sicher" e [depositSource]
  | .unresolved => .fact "Ein öffentliches Lagerhaus oder eine sichere Aufbewahrung ist ungeklärt" .unknown [depositSource]

structure Deposit where
  sale : CommercialSale.Review
  item : String
  buyerDefault : BuyerDefault
  location : Depository
  depositedAt : Observation
  deriving Repr

def Deposit.atBuyersRiskAndExpense (d : Deposit) : Guard := .all [
  d.sale.handelskauf depositSource,
  d.depositedAt.seen d.sale.assessment.asOf "Hinterlegung der Ware" [depositSource],
  d.location.eligible,
  match d.depositedAt.when? with
  | some atTime => d.buyerDefault.active d.sale d.item atTime depositSource
  | none => .fact "Annahmeverzug zum Zeitpunkt der Hinterlegung ist ungeklärt" .unknown [depositSource]]

inductive Intermediary where
  | authorisedBroker (authority : Evidence)
  | auctioneer (authority : Evidence)
  | other | unresolved
  deriving Repr

def Intermediary.qualifies : Intermediary → Guard
  | .authorisedBroker authority => .fact "Der Handelsmakler ist öffentlich gerade zu solchen Verkäufen ermächtigt"
      authority [privateSource]
  | .auctioneer authority => .fact "Die in Anspruch genommene Person ist zur öffentlichen Versteigerung befugt"
      authority [privateSource]
  | .other => .bottom
  | .unresolved => .fact "Die öffentliche Ermächtigung oder Befugnis der Person ist ungeklärt" .unknown [privateSource]

inductive SaleMethod where
  | publicAuction (publicity : Evidence)
  | privateSale (marketPrice : Evidence) (intermediary : Intermediary) (atCurrentPrice : Evidence)
  | unresolved
  deriving Repr

def SaleMethod.publicProcedure : SaleMethod → Guard
  | .publicAuction e => .fact "Es handelt sich um eine rechtlich qualifizierte öffentliche Versteigerung" e [auctionSource]
  | .privateSale .. => .bottom
  | .unresolved => .fact "Die Art des Verkaufs ist ungeklärt" .unknown [auctionSource]

def SaleMethod.privateProcedure : SaleMethod → Guard
  | .privateSale listed intermediary current => .all [
    .fact "Die Ware hat einen Börsen- oder Marktpreis" listed [privateSource],
    intermediary.qualifies,
    .fact "Der Verkauf erfolgt zum laufenden Preis" current [privateSource]]
  | .publicAuction _ => .bottom
  | .unresolved => .fact "Die Art des Verkaufs ist ungeklärt" .unknown [privateSource]

def SaleMethod.proper (m : SaleMethod) : Guard := .any [m.publicProcedure, m.privateProcedure]

def SaleMethod.mayBid (m : SaleMethod) : Guard := m.publicProcedure

structure AuctionNotice where
  givenAt : Observation
  mode : BGB.SelfHelpSale.AuctionMode
  timeMatches : Evidence
  venueMatches : Evidence
  accessMatches : Evidence
  impracticable : Evidence
  coversThisAuctionAndRecipient : Evidence := .unknown
  deriving Repr

structure SaleNotice where
  givenAt : Observation
  withoutCulpableDelay : Evidence
  impracticable : Evidence
  coversThisSaleAndRecipient : Evidence := .unknown
  deriving Repr

structure Procedure where
  method : SaleMethod
  saleAt : Moment
  threatenedAt : Observation
  perishable : Evidence
  dangerInDelay : Evidence
  threatImpracticable : Evidence
  beforeAuction : AuctionNotice
  afterSale : SaleNotice
  warningCoversThisSaleAndRecipient : Evidence := .unknown
  deriving Repr

private def strictlyBefore (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a

private def ordered (event : Observation) (asOf : Moment) (inOrder : Moment → Bool)
    (label source : String) : Guard := .all [
  event.seen asOf label [source],
  match event.when? with
  | some time => .check "Die erforderliche zeitliche Reihenfolge ist eingehalten" (inOrder time)
  | none => .fact "Die Reihenfolge der beiden Ereignisse ist ungeklärt" .unknown [source]]

def Procedure.warningGiven (p : Procedure) (source : String) : Guard := .all [
  ordered p.threatenedAt p.saleAt (fun time => strictlyBefore time p.saleAt) "Vorherige Androhung des Verkaufs" source,
  .fact "Die Androhung betrifft diesen Verkauf und wurde dem richtigen Empfänger mitgeteilt"
    p.warningCoversThisSaleAndRecipient [source]]

def Procedure.urgentWarningException (p : Procedure) : Guard := .all [
  .fact "Die Ware ist dem Verderb ausgesetzt" p.perishable [dangerSource],
  .fact "Der Aufschub des Verkaufs ist mit Gefahr verbunden" p.dangerInDelay [dangerSource]]

def Procedure.impracticalWarningException (p : Procedure) : Guard :=
  .fact "Die vorherige Verkaufsandrohung ist aus anderen Gründen untunlich"
    p.threatImpracticable [impracticalWarningSource]

def Procedure.mayOmitThreat (p : Procedure) : Guard :=
  .any [p.urgentWarningException, p.impracticalWarningException]

def Procedure.warningMet (p : Procedure) (source : String) : Guard :=
  .any [p.warningGiven source, p.mayOmitThreat]

def Procedure.publicAuctionPermitted (p : Procedure) : Guard :=
  .all [p.method.publicProcedure, p.warningMet auctionSource]

def Procedure.privateSalePermitted (p : Procedure) : Guard :=
  .all [p.method.privateProcedure, p.warningMet privateSource]

def Procedure.permitted (p : Procedure) : Guard := .any [p.publicAuctionPermitted, p.privateSalePermitted]

private def auctionDateInScope (p : Procedure) : Guard :=
  .check "Für die Versteigerung gilt die Informationspflicht in der seit 2025 geltenden Fassung"
    ((⟨date("2025-01-01"),0⟩ : Moment).noLaterThan p.saleAt)

def Procedure.auctionNoticeDuty (p : Procedure) : Guard :=
  .all [p.method.publicProcedure, auctionDateInScope p]

def Procedure.completionNoticeDuty (p : Procedure) : Guard :=
  match p.method with
  | .publicAuction _ | .privateSale .. => .top
  | .unresolved => .fact "Die Art des vollzogenen Verkaufs ist ungeklärt" .unknown [completionNoticeSource]

def Procedure.priorNoticeExcused (p : Procedure) : Guard := .all [
  p.auctionNoticeDuty,
  .fact "Die vorherige Benachrichtigung ist untunlich" p.beforeAuction.impracticable [impracticalNoticeSource]]

def Procedure.completionNoticeExcused (p : Procedure) : Guard := .all [
  p.completionNoticeDuty,
  .fact "Die nachträgliche Benachrichtigung ist untunlich" p.afterSale.impracticable [impracticalNoticeSource]]

def Procedure.priorNoticeGiven (p : Procedure) : Guard :=
  let n := p.beforeAuction
  .all [p.auctionNoticeDuty,
    ordered n.givenAt p.saleAt (fun time => strictlyBefore time p.saleAt)
      "Vorherige Mitteilung der Versteigerungsinformationen" priorNoticeSource,
    .fact "Die Informationen betreffen diese Auktion und den richtigen Empfänger"
      n.coversThisAuctionAndRecipient [priorNoticeSource],
    .fact "Der zutreffende Zeitpunkt der Versteigerung wurde mitgeteilt" n.timeMatches [priorNoticeSource],
    n.mode.qualified,
    match n.mode with
    | .onsite .. => .fact "Der zutreffende Versteigerungsort wurde mitgeteilt" n.venueMatches [priorNoticeSource]
    | .virtual .. => .fact "Die zutreffenden Zugangsdaten wurden mitgeteilt" n.accessMatches [priorNoticeSource]
    | .hybrid .. => .all [
      .fact "Der zutreffende Versteigerungsort wurde mitgeteilt" n.venueMatches [priorNoticeSource],
      .fact "Die zutreffenden Zugangsdaten wurden mitgeteilt" n.accessMatches [priorNoticeSource]]
    | .unknown | .disputed => .fact "Welche Informationen die Versteigerungsart erfordert, ist ungeklärt" .unknown [priorNoticeSource]]

def SaleNotice.given (n : SaleNotice) (saleAt : Moment) (assessment : CompanyRegister.Assessment)
    (source : String) : Guard := .all [
  ordered n.givenAt assessment.asOf (strictlyBefore saleAt) "Nachricht an den Empfänger nach Vollzug des Verkaufs" source,
  .fact "Die Nachricht betrifft den vollzogenen Verkauf und dessen richtigen Empfänger"
    n.coversThisSaleAndRecipient [source],
  .fact "Die Nachricht wurde unverzüglich gegeben" n.withoutCulpableDelay [source]]

def Procedure.completionNoticeGiven (p : Procedure) (assessment : CompanyRegister.Assessment) : Guard :=
  .all [p.completionNoticeDuty, p.afterSale.given p.saleAt assessment completionNoticeSource]

structure Review where
  sale : CommercialSale.Review
  item : String
  buyerDefault : BuyerDefault
  procedure : Procedure
  completed : Evidence
  priorOmissionCausedDamage : Evidence
  completionOmissionCausedDamage : Evidence
  completionNoticeOverdue : Evidence
  deriving Repr

def Review.scope (r : Review) (source : String) : Guard := .all [
  r.sale.handelskauf source,
  r.buyerDefault.active r.sale r.item r.procedure.saleAt source]

def Review.publicAuctionPermitted (r : Review) : Guard :=
  .all [r.scope auctionSource, r.procedure.publicAuctionPermitted]

def Review.privateSalePermitted (r : Review) : Guard :=
  .all [r.scope privateSource, r.procedure.privateSalePermitted]

def Review.saleCompleted (r : Review) (source : String) : Guard := .all [
  r.scope source,
  .fact "Der bezeichnete Verkauf wurde vollzogen" r.completed [source]]

def Review.buyersAccount (r : Review) : Guard := .all [
  r.saleCompleted accountSource, r.procedure.permitted]

def Review.partiesMayBid (r : Review) : Guard := .all [
  r.publicAuctionPermitted, r.procedure.method.mayBid]

def Review.auctionInformationRequired (r : Review) : Guard := .all [
  r.scope priorNoticeSource, r.procedure.auctionNoticeDuty, .deny r.procedure.priorNoticeExcused]

def Review.completionInformationRequired (r : Review) : Guard := .all [
  r.saleCompleted completionNoticeSource, r.procedure.completionNoticeDuty, .deny r.procedure.completionNoticeExcused]

def Review.damagesFromNoticeOmission (r : Review) : Guard :=
  .any [
    .all [r.saleCompleted damageSource, r.auctionInformationRequired, .deny r.procedure.priorNoticeGiven,
      .fact "Die fehlende vorherige Versteigerungsinformation hat gerade diesen Schaden verursacht"
        r.priorOmissionCausedDamage [damageSource]],
    .all [r.completionInformationRequired, .deny (r.procedure.completionNoticeGiven r.sale.assessment),
      .fact "Die Zeit zur unverzüglichen Nachricht ist verstrichen" r.completionNoticeOverdue [damageSource],
      .fact "Die fehlende unverzügliche Nachricht vom Verkauf hat gerade diesen Schaden verursacht"
        r.completionOmissionCausedDamage [damageSource]]]

def Review.noticeMayBeOmitted (r : Review) : Guard := .any [
  .all [r.scope impracticalNoticeSource, r.procedure.priorNoticeExcused],
  .all [r.saleCompleted impracticalNoticeSource, r.procedure.completionNoticeExcused]]

end GermanLegalLean.HGB.SelfHelpSale
