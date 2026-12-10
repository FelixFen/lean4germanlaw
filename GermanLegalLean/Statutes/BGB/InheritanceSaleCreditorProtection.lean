import GermanLegalLean.Statutes.BGB.InheritanceSaleInternalAccounts
import GermanLegalLean.Statutes.BGB.EstateInventory

namespace GermanLegalLean.BGB.InheritanceSaleCreditorProtection

open CompulsoryShareBasics (fact gap emit)
open CompulsoryShareDeprivation (strictlyBefore)
open PerformanceBreach (Occurrence)
open InheritanceSaleAgreement (Key Review)
open InheritanceSaleInternalAccounts (DebtKey DebtLedger InteriorDebt Transfer)
open InheritanceSaleDelivery (Money)

abbrev buyersDebtSource := "bgb.2382.1.1.buyer-answers-to-estate-creditors-from-conclusion"
abbrev survivingSellerSource := "bgb.2382.1.1.sellers-liability-survives-the-sale"
abbrev internalDisparitySource := "bgb.2382.1.2.creditor-liability-includes-debts-not-internally-assumed"
abbrev exclusionUnenforceableSource := "bgb.2382.2.1.parties-cannot-exclude-or-restrict-buyers-liability-to-estate-creditors"
abbrev limitedSource := "bgb.2383.1.1.rules-for-limiting-an-heirs-liability-apply-to-buyer"
abbrev unrestrictedSource := "bgb.2383.1.2.buyer-unrestricted-in-the-extent-seller-was-unrestricted-at-sale"
abbrev claimMembershipSource := "bgb.2383.1.3.buyers-purchase-claims-are-treated-as-estate-assets-when-liability-is-limited"
abbrev sharedInventorySource := "bgb.2383.2.1.proper-inventory-benefits-other-side-unless-other-side-is-unrestricted"
abbrev mustNotifySource := "bgb.2384.1.1.seller-owes-prompt-notification-of-sale-and-identifies-buyer-to-probate-court"
abbrev buyerSubstitutesSource := "bgb.2384.1.2.buyers-notification-substitutes-for-sellers-notification"
abbrev inspectionSource := "bgb.2384.2.1.court-allows-inspection-of-notification-on-showing-a-legal-interest"

structure CreditorClaim where
  account : DebtLedger
  claimant : String
  measuredAt : Tick
  entitlementAndContinuingCreditorStatusInThisExtent : Evidence := .unknown
  deriving Repr

private def establishedInterest (t : Transfer) (s : String) : Guard :=
  let a := t.review.contract
  match t with
  | .purchase r => r.contract.vestedInheritance s
  | .corresponding _ =>
    match a.title with
    | .acquiredUnderEarlierAgreement .. => a.previouslyAcquired s
    | _ => a.vestedInheritance s

def CreditorClaim.scopeWithin (c : CreditorClaim) (t : Transfer) (s : String) : Guard := .all [
  t.valid,establishedInterest t s,c.account.eligibleWithin t c.measuredAt s,
  .check "Derselbe konkret betroffene Nachlassgläubiger prüft die Forderung ab der maßgeblichen Wirksamkeit"
    (c.claimant == c.account.key.creditor && !c.claimant.isEmpty &&
      c.claimant != t.review.contract.seller &&
      t.event.atTime ≤ c.measuredAt),
  fact s "Die konkret bezeichnete Person ist für genau diese Forderung und diesen Ausschnitt tatsächlich Nachlassgläubiger"
    c.entitlementAndContinuingCreditorStatusInThisExtent]

def CreditorClaim.scope (c : CreditorClaim) (r : Review) (s : String) : Guard :=
  c.scopeWithin (.purchase r) s

def CreditorClaim.outstandingWithin (c : CreditorClaim) (t : Transfer) (s : String) : Option Money :=
  c.account.remainingWithin t c.measuredAt s

def CreditorClaim.outstanding (c : CreditorClaim) (r : Review) (s : String) : Option Money :=
  c.outstandingWithin (.purchase r) s

def CreditorClaim.payableWithin (c : CreditorClaim) (t : Transfer) (s : String) : Guard := .all [
  c.scopeWithin t s,
  (c.outstandingWithin t s).elim (gap s "Positiver offener Rest des genau zugeordneten externen Zahlungsanspruchs ist bestimmt")
    (fun value => .check "Ein positiver Teil der bezeichneten Nachlassforderung besteht gegen den rechtlich geprüften Verpflichteten fort" (value.units > 0))]

def CreditorClaim.payable (c : CreditorClaim) (r : Review) (s : String) : Guard :=
  c.payableWithin (.purchase r) s

def CreditorClaim.payableByRecipientWithin (c : CreditorClaim) (t : Transfer) (s : String) : Guard := .all [
  c.payableWithin t s,.check "Der Gläubiger ist eine vom in Anspruch genommenen Erwerber verschiedene Person"
    (c.claimant != t.review.contract.buyer)]

def CreditorClaim.payableByBuyer (c : CreditorClaim) (r : Review) (s : String) : Guard :=
  c.payableByRecipientWithin (.purchase r) s

structure SellerContinuance where
  account : DebtKey
  atTime : Tick
  actualSellerLiabilityForThisDebtContinues : Evidence := .unknown
  deriving Repr

def SellerContinuance.establishedFor (v : SellerContinuance) (c : CreditorClaim) : Guard :=
  if v.account != c.account.key || v.atTime != c.measuredAt then
    gap survivingSellerSource "Geprüfte Haftung des Verkäufers betrifft denselben Anspruch und Bewertungszeitpunkt"
  else fact survivingSellerSource "Die nach diesem Rechtsgrund bestehende Haftung der Verkäuferperson gilt im ausgewerteten Umfang fort"
    v.actualSellerLiabilityForThisDebtContinues

inductive PrivateKind where
  | exclusion | limitation
  deriving Repr

structure PrivateClause where
  account : DebtKey
  clause : String
  kind : PrivateKind
  privateAgreementPurportsToLimitExternalLiabilityInThisExtent : Evidence := .unknown
  deriving Repr

structure CreditorProtection where
  claim : CreditorClaim
  seller : Option SellerContinuance := none
  internalDebt : Option InteriorDebt := none
  attemptedClause : Option PrivateClause := none
  deriving Repr

def CreditorProtection.recipientLiableWithin (p : CreditorProtection) (t : Transfer) : Guard :=
  p.claim.payableByRecipientWithin t buyersDebtSource

def CreditorProtection.buyerLiable (p : CreditorProtection) (r : Review) : Guard :=
  p.recipientLiableWithin (.purchase r)

def CreditorProtection.transferorAlsoLiableWithin (p : CreditorProtection) (t : Transfer) : Guard := .all [
  p.claim.payableWithin t survivingSellerSource,
  p.seller.elim (gap survivingSellerSource "Eigenständiges Fortbestehen der Verkäuferhaftung für diese Forderung ist festgestellt")
    (·.establishedFor p.claim)]

def CreditorProtection.sellerAlsoLiable (p : CreditorProtection) (r : Review) : Guard :=
  p.transferorAlsoLiableWithin (.purchase r)

def CreditorProtection.externalDespiteInternalWithin (p : CreditorProtection) (t : Transfer) : Guard :=
  .all [p.claim.payableByRecipientWithin t internalDisparitySource,
    p.internalDebt.elim (gap internalDisparitySource "Interne Lastzuweisung zu exakt derselben Nachlassforderung ist beurteilt") (fun burden =>
      if burden.ledger.key == p.claim.account.key then .deny (burden.chargeWithin t)
      else gap internalDisparitySource "Die interne Prüfung gehört zu derselben Schuld und genau diesem Anspruchsausschnitt")]

def CreditorProtection.externalDespiteInternal (p : CreditorProtection) (r : Review) : Guard :=
  p.externalDespiteInternalWithin (.purchase r)

def CreditorProtection.privateExclusionIneffectiveWithin (p : CreditorProtection) (t : Transfer) : Guard := .all [
  p.claim.scopeWithin t exclusionUnenforceableSource,
  .check "Der konkret geschützte Gläubiger ist eine andere Person als der Erwerber" (p.claim.claimant != t.review.contract.buyer),
  p.attemptedClause.elim (gap exclusionUnenforceableSource "Versuchte Vereinbarung über externe Haftung zu dieser Forderung ist konkret festgestellt") (fun x => .all [
    .check "Die zwischen Käufer und Verkäufer vereinbarte Klausel ist auf genau diese Nachlassforderung bezogen"
      (x.account == p.claim.account.key && !x.clause.isEmpty),
    fact exclusionUnenforceableSource "Käufer und Verkäufer vereinbarten eine Ausschluss- oder Beschränkungsklausel gegenüber diesem Gläubiger"
      x.privateAgreementPurportsToLimitExternalLiabilityInThisExtent])]

def CreditorProtection.clauseAgainstCreditorIsIneffective (p : CreditorProtection) (r : Review) : Guard :=
  p.privateExclusionIneffectiveWithin (.purchase r)

def CreditorProtection.findings (p : CreditorProtection) (r : Review) : List (Branch String) :=
  let a := r.contract
  let c := p.claim
  let subject := a.deed ++ " · " ++ c.claimant ++ " · " ++ c.account.key.claimId ++ " · " ++ c.account.key.extent
  let time := some c.measuredAt
  [emit "2382-buyer-liability-for-the-exact-outstanding-debt" (subject ++ " · " ++ a.buyer)
    ((c.outstanding r buyersDebtSource).elim "Die Außenhaftung des Käufers gegenüber dem konkret bezeichneten Gläubiger ist für diese Schuld zu prüfen."
      (fun q => "Der Käufer haftet dem bezeichneten Nachlassgläubiger für den geprüften Restbetrag von " ++ q.text ++ "."))
    buyersDebtSource (p.buyerLiable r) time,
   emit "2382-sellers-continuing-liability-for-the-exact-debt" (subject ++ " · " ++ a.seller)
    "Im konkret festgestellten Umfang bleibt die Verkäuferperson nach dem Kauf für dieselbe Nachlassverbindlichkeit dem Gläubiger verpflichtet."
    survivingSellerSource (p.sellerAlsoLiable r) time,
   emit "2382-creditor-retains-buyer-liability-despite-no-internal-performance-duty" (subject ++ " · " ++ a.buyer)
    "Für genau diese Forderung besteht die Haftung gegenüber dem Gläubiger, obwohl die Zahlungspflicht des Käufers gegenüber dem Verkäufer im konkreten Innenverhältnis ausgeschlossen ist."
    internalDisparitySource (p.externalDespiteInternal r) time,
   emit "2382-ineffective-private-exclusion-or-restriction-against-this-creditor" (subject ++ p.attemptedClause.elim "" (fun c => " · " ++ c.clause))
    "Die belegte Vereinbarung zwischen Verkäufer und Käufer kann die gesetzliche Außenhaftung gegenüber diesem Gläubiger weder ausschließen noch beschränken."
    exclusionUnenforceableSource (p.clauseAgainstCreditorIsIneffective r) time]

inductive SellerLiabilityAtSale where
  | unrestricted (account : DebtKey) (basis : String) (effective : Occurrence)
      (legallyUnrestrictedForThisCreditorAndExtentAtConclusion : Evidence)
  | notUnrestrictedAfterReview (account : DebtKey) (legallyExcludedAtConclusion : Evidence)
  | unknown | disputed
  deriving Repr

def SellerLiabilityAtSale.atEffect (v : SellerLiabilityAtSale) (c : CreditorClaim) (t : Transfer) : Guard :=
  let s := unrestrictedSource
  let r := t.review
  match v with
  | .unrestricted account cause effective e =>
    if account != c.account.key || cause.isEmpty || effective.name.isEmpty then
      gap s "Entstehung der unbeschränkten Haftung wurde genau für diesen Gläubiger und Forderungsausschnitt geprüft"
    else if effective.established == .yes && effective.atTime < r.contract.estate.fallAt then
      fact s "Die positiv belegte Begründung unbeschränkter Verkäuferhaftung für diesen Erbfall ist früher als der Erbfall datiert" .disputed
    else if effective.established == .yes &&
        ((effective.name == r.contract.agreedAt.name && effective.atTime != r.contract.agreedAt.atTime) ||
         (effective.name == t.event.name && effective.atTime != t.event.atTime)) then
      fact s "Vertrag, maßgeblicher Vollzug und Entstehung der unbeschränkten Haftung teilen eine Kennung bei verschiedenen bestätigten Zeiten" .disputed
    else if effective.established == .yes && effective.atTime > t.event.atTime then
      gap s "Der spätere Haftungsgrund klärt die Veräußererhaftung beim maßgeblichen Ereignis noch nicht"
    else .all [effective.observed t.event.atTime "Rechtlich maßgebliche Entstehung dieser unbeschränkten Haftung" [s],
      fact s "Für diesen konkret bestimmten Ausschnitt haftete der Veräußerer bereits beim maßgeblichen Ereignis unbeschränkt" e]
  | .notUnrestrictedAfterReview key e =>
    if key == c.account.key then .deny (fact s "Unbeschränkte Verkäuferhaftung für genau diese Forderung beim Abschluss ist ausgeschlossen" e)
    else gap s "Die zur früheren Verkäuferhaftung geprüfte Forderung betrifft denselben Gläubiger und Ausschnitt"
  | .unknown => gap s "Rechtlicher Umfang der Verkäuferhaftung gegenüber diesem Gläubiger bei Kaufabschluss ist festgestellt"
  | .disputed => fact s "Unbeschränkte Verkäuferhaftung für genau diesen Ausschnitt beim Kaufabschluss ist streitig" .disputed

def SellerLiabilityAtSale.inThisExtent (v : SellerLiabilityAtSale) (c : CreditorClaim) (r : Review) : Guard :=
  v.atEffect c (.purchase r)

structure BuyerLimitation where
  claim : DebtKey
  observedAt : Tick
  basis : String
  restrictionToTheInheritedEstateLegallyEstablishedHere : Evidence := .unknown
  deriving Repr

def BuyerLimitation.applicable (v : BuyerLimitation) (c : CreditorClaim) : Guard := .all [
  .check "Die gewöhnliche Beschränkungsprüfung des Käufers betrifft dieselbe Forderung und Rechtszeit"
    (v.claim == c.account.key && v.observedAt == c.measuredAt && !v.basis.isEmpty),
  fact limitedSource "Die im konkret bezeichneten Fall auf den Erwerber entsprechend angewandte Haftungsbeschränkung ist rechtlich bestätigt"
    v.restrictionToTheInheritedEstateLegallyEstablishedHere]

structure PurchasedClaim where
  sale : Key
  buyer : String
  rightId : String
  extent : String
  derivesFromThisSpecificPurchaseInThisExtent : Evidence := .unknown
  deriving Repr

structure ExtentReview where
  creditor : CreditorClaim
  inheritedRestriction : SellerLiabilityAtSale
  ownLimitation : Option BuyerLimitation := none
  purchaseClaim : Option PurchasedClaim := none
  deriving Repr

def ExtentReview.independentLimitation (l : ExtentReview) : Guard :=
  l.ownLimitation.elim (gap limitedSource "Konkret angewandte Begrenzungsmöglichkeit des Käufers ist festgestellt")
    (·.applicable l.creditor)

def ExtentReview.disputedExtentWithin (l : ExtentReview) (t : Transfer) : Bool :=
  l.independentLimitation.established && (l.inheritedRestriction.atEffect l.creditor t).established

def ExtentReview.disputedExtent (l : ExtentReview) (r : Review) : Bool :=
  l.disputedExtentWithin (.purchase r)

def ExtentReview.unrestrictedWithin (l : ExtentReview) (t : Transfer) : Guard := .all [
  l.creditor.payableByRecipientWithin t unrestrictedSource,
  if l.disputedExtentWithin t then fact unrestrictedSource
    "Die behauptete unbeschränkte Haftung aus der Veräußererstellung widerspricht für denselben Forderungsausschnitt der belegten Beschränkung" .disputed
  else l.inheritedRestriction.atEffect l.creditor t]

def ExtentReview.unrestrictedFromSeller (l : ExtentReview) (r : Review) : Guard :=
  l.unrestrictedWithin (.purchase r)

def ExtentReview.estateLimitedWithin (l : ExtentReview) (t : Transfer) : Guard :=
  .all [l.creditor.payableByRecipientWithin t limitedSource,
    if l.disputedExtentWithin t then fact limitedSource
      "Belegte Beschränkung der Erwerberhaftung widerspricht für denselben Ausschnitt der fortwirkenden unbeschränkten Veräußererhaftung" .disputed
    else .all [.deny (l.inheritedRestriction.atEffect l.creditor t),l.independentLimitation]]

def ExtentReview.estateLimited (l : ExtentReview) (r : Review) : Guard :=
  l.estateLimitedWithin (.purchase r)

def ExtentReview.acquisitionClaimWithin (l : ExtentReview) (t : Transfer) : Guard :=
  let r := t.review
  .all [
  l.estateLimitedWithin t,
  l.purchaseClaim.elim (gap claimMembershipSource "Der relevante Anspruch aus genau diesem Erbschaftskauf ist festgestellt")
    (fun p => .all [.check "Anspruch aus dem Erbschaftskauf, Käufer und Verkaufsumfang sind eindeutig derselben Vereinbarung zugeordnet"
      (p.sale == r.contract.key && p.buyer == r.contract.buyer && !p.rightId.isEmpty && !p.extent.isEmpty),
      fact claimMembershipSource "Der konkret bezeichnete Käuferanspruch folgt rechtlich im bezeichneten Umfang aus genau diesem Kauf"
        p.derivesFromThisSpecificPurchaseInThisExtent])]

def ExtentReview.purchaseClaimAsEstateAsset (l : ExtentReview) (r : Review) : Guard :=
  l.acquisitionClaimWithin (.purchase r)

def ExtentReview.findings (l : ExtentReview) (r : Review) : List (Branch String) :=
  let c := l.creditor
  let subject := r.contract.deed ++ " · " ++ r.contract.buyer ++ " · " ++ c.claimant ++ " · " ++ c.account.key.claimId ++ " · " ++ c.account.key.extent
  let time := some c.measuredAt
  [emit "2383-rules-on-ordinary-estate-liability-limitation-apply" subject
    "Für die konkret festgestellte Käuferhaftung gegenüber dem Nachlassgläubiger sind die Vorschriften über die Haftungsbeschränkung des Erben anwendbar."
    limitedSource (c.payableByBuyer r limitedSource) time,
   emit "2383-buyers-unrestricted-liability-follows-the-sellers-established-status-at-closing" subject
    "Der Käufer haftet im konkret belegten Umfang unbeschränkt, in dem der Verkäufer schon beim Abschluss unbeschränkt haftete."
    unrestrictedSource (l.unrestrictedFromSeller r) time,
   emit "2383-when-buyer-is-estate-limited-the-purchase-claim-counts-as-estate-asset"
    (subject ++ l.purchaseClaim.elim "" (fun p => " · " ++ p.rightId ++ " · " ++ p.extent))
    "Bei der belegten Beschränkung der Käuferhaftung auf die Erbschaft gilt der konkret bezeichnete Anspruch des Käufers aus dem Erbschaftskauf als Bestandteil der Erbschaft."
    claimMembershipSource (l.purchaseClaimAsEstateAsset r) time]

inductive ContractRole where
  | seller | buyer
  deriving BEq, Repr

def ContractRole.party (side : ContractRole) (k : Key) : String := match side with
  | .seller => k.seller
  | .buyer => k.buyer

def ContractRole.other (side : ContractRole) : ContractRole := match side with
  | .seller => .buyer
  | .buyer => .seller

structure InventoryCoverage where
  contract : Key
  individualBook : String
  recordedShare : String
  thatSpecificInventoriedShareCorrespondsToTheTransactionScope : Evidence := .unknown
  deriving Repr

structure InventoryEffect where
  account : DebtKey
  madeBy : ContractRole
  identifiedPreparer : String
  scope : EstateInventory.Matter
  book : EstateInventory.Inventory.Book
  completed : Occurrence
  coverage : InventoryCoverage
  treatedAsLegallyEstablishedInventoryInThisCapacity : Evidence := .unknown
  liabilityOfOtherSideUnrestrictedForThisAccount : Evidence := .unknown
  deriving Repr

def InventoryEffect.benefitsOtherSideWithin (i : InventoryEffect) (t : Transfer) (c : CreditorClaim) : Guard :=
  let a := t.review.contract
  let s := sharedInventorySource
  .all [c.scopeWithin t s,
    .check "Ordnungsgemäßes Inventar ist dem veräußerten Erbteil, Erbfall, Nachlass und der konkret aufnehmenden Vertragspartei zugeordnet"
      (i.account == c.account.key && i.scope.context.id == a.estate.id && i.scope.context.estate == a.estate.estate &&
        i.scope.context.decedent == a.estate.decedent && i.scope.context.fallAt == a.estate.fallAt &&
        i.scope.context.asOf == a.estate.asOf && i.identifiedPreparer == i.madeBy.party a.key &&
        i.scope.heir.heir == i.identifiedPreparer && !i.completed.name.isEmpty && i.coverage.contract == a.key &&
        i.coverage.individualBook == i.book.id && i.coverage.recordedShare == i.scope.share),
    i.book.contents i.scope,i.book.values,
    fact s "Die Inventarisierung erfasst genau den vom Käufer erworbenen Nachlass oder Erbteil"
      i.coverage.thatSpecificInventoriedShareCorrespondsToTheTransactionScope,
    i.completed.observed c.measuredAt "Tatsächlich errichtetes Inventar über den konkret veräußerten Nachlass oder Erbteil" [s],
    strictlyBefore a.opening i.completed s "Nachlassbezogenes Inventar ist nach dem tatsächlich eingetretenen Erbfall errichtet",
    t.agreementAlias i.completed s "Errichtung des Inventars und Vereinbarung oder Vollzug sind als eigenständige Vorgänge unter derselben Kennung eingetragen",
    (match i.madeBy with
     | .seller => .top
     | .buyer => strictlyBefore t.event i.completed s "Der Erwerber errichtete das ausgewertete Inventar in seiner Erwerberstellung"),
    fact s "Das genau bezeichnete Inventar ist durch diese Partei in ihrer konkreten Stellung rechtlich wirksam errichtet"
      i.treatedAsLegallyEstablishedInventoryInThisCapacity,
    .deny (fact s "Der konkret andere Teil haftet im geprüften Forderungsausschnitt unbeschränkt" i.liabilityOfOtherSideUnrestrictedForThisAccount)]

def InventoryEffect.mayBenefitTheOtherSide (i : InventoryEffect) (r : Review) (c : CreditorClaim) : Guard :=
  i.benefitsOtherSideWithin (.purchase r) c

def InventoryEffect.finding (i : InventoryEffect) (r : Review) (c : CreditorClaim) : Branch String :=
  let a := r.contract
  emit "2383-valid-inventory-benefits-the-other-party-for-the-identified-liability"
    (a.deed ++ " · " ++ i.book.id ++ " · " ++ i.identifiedPreparer ++ " · " ++ i.madeBy.other.party a.key ++ " · " ++ c.account.key.claimId)
    "Das tatsächlich wirksam errichtete Inventar kommt der anderen Vertragspartei im ausgewerteten Ausschnitt zugute, soweit ihre Haftung darin begrenzt ist."
    sharedInventorySource (i.mayBenefitTheOtherSide r c) (some (max a.agreedAt.atTime i.completed.atTime))

structure NotificationScope where
  sale : Key
  probateCourt : String
  competentForThisEstate : Evidence := .unknown
  deriving BEq, Repr

def NotificationScope.within (s : NotificationScope) (t : Transfer) (source : String) : Guard := .all [t.valid,
  .check "Erbschaftsveräußerung und angesprochenes Nachlassgericht sind eindeutig bezeichnet"
    (s.sale == t.review.contract.key && !s.probateCourt.isEmpty),
  fact source "Das bezeichnete Nachlassgericht ist für den konkret betroffenen Nachlass zuständig" s.competentForThisEstate]

def NotificationScope.verified (s : NotificationScope) (r : Review) (source : String) : Guard :=
  s.within (.purchase r) source

structure Notice where
  sale : Key
  role : ContractRole
  notifier : String
  court : String
  identifiedBuyer : String
  identifiedSale : String
  delivery : Occurrence
  receivedAsAnEffectiveNotification : Evidence := .unknown
  filedWithoutCulpableDelay : Evidence := .unknown
  deriving Repr

def Notice.effectiveWithin (n : Notice) (s : NotificationScope) (t : Transfer) (source : String) : Guard :=
  let a := t.review.contract
  .all [s.within t source,
    .check "Zugang der konkreten Anzeige, Verkauf und namentlich bezeichneter Käufer gehören zum zuständigen Gerichtsverfahren"
      (n.sale == a.key && n.notifier == n.role.party a.key && n.court == s.probateCourt && n.identifiedBuyer == a.buyer &&
        n.identifiedSale == a.deed && !n.delivery.name.isEmpty),
    n.delivery.observed a.estate.asOf "Die genau bezeichnete Anzeige ging beim zuständigen Nachlassgericht ein" [source],
    (let separate := t.agreementAlias n.delivery source "Veräußerung beziehungsweise Vollzug und Zugang der Anzeige teilen dieselbe bestätigte Kennung"
     if separate.established then strictlyBefore t.event n.delivery source
       "Die Anzeige bezieht sich auf die wirksame Veräußerung und ging nach dem maßgeblichen Ereignis zu"
     else separate),
    fact source "Die Angabe über den konkret geschlossenen Verkauf und die beurteilte Käuferperson wurde wirksam beim Nachlassgericht angezeigt"
      n.receivedAsAnEffectiveNotification]

def Notice.effective (n : Notice) (s : NotificationScope) (r : Review) (source : String) : Guard :=
  n.effectiveWithin s (.purchase r) source

structure NotificationReview where
  scope : NotificationScope
  creditor : CreditorClaim
  sellerNotice : Option Notice := none
  buyerNotice : Option Notice := none
  deriving Repr

def NotificationReview.owesWithin (n : NotificationReview) (t : Transfer) : Guard := .all [
  n.scope.within t mustNotifySource,n.creditor.payableWithin t mustNotifySource]

def NotificationReview.owesNotice (n : NotificationReview) (r : Review) : Guard :=
  n.owesWithin (.purchase r)

def NotificationReview.distinctNotices (n : NotificationReview) : Guard :=
  match n.sellerNotice,n.buyerNotice with
  | some seller,some buyer =>
    if seller.sale == n.scope.sale && buyer.sale == n.scope.sale && seller.role == .seller && buyer.role == .buyer &&
        seller.delivery.established == .yes && buyer.delivery.established == .yes && seller.delivery.name == buyer.delivery.name &&
        seller.delivery.atTime != buyer.delivery.atTime then
      fact buyerSubstitutesSource "Zwei Anzeigen werden unter derselben Ereigniskennung mit verschiedenen bestätigten Zeiten geführt" .disputed
    else .top
  | _,_ => .top

def NotificationReview.substitutedWithin (n : NotificationReview) (t : Transfer) : Guard := .all [
  n.owesWithin t,n.distinctNotices,
  n.buyerNotice.elim (gap buyerSubstitutesSource "Eine die Anzeige ersetzende Mitteilung des eindeutig benannten Erwerbers liegt vor")
    (fun p => .all [.check "Die ersetzende Anzeige stammt vom konkret bezeichneten Erwerber" (p.role == .buyer),
      p.effectiveWithin n.scope t buyerSubstitutesSource])]

def NotificationReview.substituted (n : NotificationReview) (r : Review) : Guard :=
  n.substitutedWithin (.purchase r)

private def NotificationReview.sellerPrompt (n : NotificationReview) (r : Review) : Guard :=
  n.sellerNotice.elim (gap mustNotifySource "Tatsächlich wirksame Anzeige des Verkäufers und rechtzeitiger Zugang sind geprüft") (fun p => .all [
    .check "Geprüfte eigene Anzeige stammt vom konkret bezeichneten Verkäufer" (p.role == .seller),p.effective n.scope r mustNotifySource,
    fact mustNotifySource "Der zeitliche Vorgang erfüllt das für die Anzeige geltende Unverzüglichkeitserfordernis" p.filedWithoutCulpableDelay])

private def NotificationReview.buyerPrompt (n : NotificationReview) (r : Review) : Guard :=
  n.buyerNotice.elim (gap buyerSubstitutesSource "Unverzügliche Wirkung des durch den Käufer ersetzenden Zugangs ist geprüft") (fun p => .all [
    n.substituted r,fact buyerSubstitutesSource "Die ersetzende Anzeige erfolgte im konkret geprüften Umfang unverzüglich" p.filedWithoutCulpableDelay])

def NotificationReview.promptPerformance (n : NotificationReview) (r : Review) : Guard := .all [n.owesNotice r,n.distinctNotices,
  .any [n.sellerPrompt r,n.buyerPrompt r]]

def NotificationReview.promptAccessTime (n : NotificationReview) (r : Review) : Option Tick :=
  let first := if (n.sellerPrompt r).established then n.sellerNotice.map (·.delivery.atTime) else none
  let second := if (n.buyerPrompt r).established then n.buyerNotice.map (·.delivery.atTime) else none
  match first,second with
  | some a,some b => some (min a b)
  | some a,none | none,some a => some a
  | none,none => none

def NotificationReview.findings (n : NotificationReview) (r : Review) : List (Branch String) :=
  let a := r.contract
  let subject := a.deed ++ " · " ++ n.creditor.claimant ++ " · " ++ a.seller ++ " · " ++ a.buyer ++ " · " ++ n.scope.probateCourt
  [emit "2384-seller-owes-prompt-notice-of-sale-and-buyers-name" subject
    "Der Verkäufer schuldet dem Nachlassgläubiger die unverzügliche Anzeige des genau bezeichneten Kaufs und des Käufers beim Nachlassgericht."
    mustNotifySource (n.owesNotice r) (some a.agreedAt.atTime),
   emit "2384-buyers-effective-notification-substitutes-sellers-notification" subject
    "Für den konkret bezeichneten Erbschaftskauf ersetzt die beim zuständigen Gericht wirksam eingegangene Käuferanzeige die Anzeige des Verkäufers."
    buyerSubstitutesSource (n.substituted r) (n.buyerNotice.map (·.delivery.atTime)),
   emit "2384-prompt-effective-performance-of-the-notification-duty" subject
    "Der konkret zugeordnete Zugang der erforderlichen Anzeige erfüllte das rechtlich beurteilte Unverzüglichkeitserfordernis."
    mustNotifySource (n.promptPerformance r) (n.promptAccessTime r)]

structure Inspection where
  scope : NotificationScope
  lodged : Notice
  applicant : String
  request : Occurrence
  legallyPlausibleInterestInThisNotice : Evidence := .unknown
  deriving Repr

def Inspection.permitsWithin (i : Inspection) (t : Transfer) : Guard := .all [
  i.lodged.effectiveWithin i.scope t inspectionSource,
  .check "Die konkret einsichtssuchende Person und ihr rechtlich geprüftes Ersuchen sind bezeichnet" (!i.applicant.isEmpty && !i.request.name.isEmpty),
  i.request.observed t.review.contract.estate.asOf "Konkrete Einsicht in die nachweislich vorliegende zugeordnete Anzeige wurde begehrt" [inspectionSource],
  strictlyBefore i.lodged.delivery i.request inspectionSource "Die konkret erbetene Anzeige liegt bei dem geprüften Ersuchen bereits vor",
  fact inspectionSource "Die einsichtssuchende Person hat für diese Anzeige ein rechtliches Interesse glaubhaft gemacht" i.legallyPlausibleInterestInThisNotice]

def Inspection.permits (i : Inspection) (r : Review) : Guard := i.permitsWithin (.purchase r)

def Inspection.finding (i : Inspection) (r : Review) : Branch String :=
  emit "2384-court-must-allow-inspection-for-the-applicants-plausible-legal-interest"
    (r.contract.deed ++ " · " ++ i.applicant ++ " · " ++ i.scope.probateCourt ++ " · " ++ i.lodged.delivery.name)
    "Das zuständige Nachlassgericht hat dieser Person aufgrund des glaubhaft gemachten rechtlichen Interesses Einsicht in die konkret bezeichnete Anzeige zu gestatten."
    inspectionSource (i.permits r) (some i.request.atTime)

namespace Examples

open InheritanceSaleAgreement.Examples (estate sale base happening)
open InheritanceSaleInternalAccounts.Examples (loanAccount loanKey exceptionByAgreement sellerPrepayment)

def creditor : CreditorClaim := ⟨loanAccount,loanKey.creditor,estate.asOf,.yes⟩
private def privateClause : PrivateClause := ⟨loanKey,"Außenhaftungsausschluss AK11",.exclusion,.yes⟩
def protection : CreditorProtection := ⟨creditor,some ⟨loanKey,estate.asOf,.yes⟩,some exceptionByAgreement,some privateClause⟩
private def onWrongDebt : CreditorProtection := {protection with attemptedClause := some {privateClause with account.claimId := "Fremde Forderung"}}
private def afterFullExtinction : CreditorProtection :=
  let finalPayment := {sellerPrepayment with faceAmountAppliedToTheDebt.units := 100000}
  {protection with claim.account.payments := [finalPayment]}

private def sellerLimit : SellerLiabilityAtSale := .unrestricted loanKey "Ordnungsgemäß ermittelter Ablauf der Inventarfrist"
  (happening "Eintritt der unbeschränkten Haftung bei Inventarfristablauf" 260) .yes
private def lateLimit : SellerLiabilityAtSale := .unrestricted loanKey "Im genau bezeichneten Fall späterer Eintritt der Verkäuferhaftung"
  (happening "Erst später eingetretene unbeschränkte Haftung" 460) .yes
private def earlierThanDeath : SellerLiabilityAtSale := .unrestricted loanKey "Behaupteter früherer Ablauf der Inventarfrist"
  (happening "Inventarfrist angeblich vor dem Erbfall" 48) .yes
private def ordinaryDue : ExtentReview := ⟨creditor,sellerLimit,none,none⟩
private def late : ExtentReview := {ordinaryDue with inheritedRestriction := lateLimit}
private def previousDeath : ExtentReview := {ordinaryDue with inheritedRestriction := earlierThanDeath}
private def exactBounded : BuyerLimitation := ⟨loanKey,estate.asOf,"Zugeordnete Beschränkung der Haftung auf die genaue Erbschaft",.yes⟩
private def foreignRange : ExtentReview := {ordinaryDue with ownLimitation := some {exactBounded with claim.claimId := "Fremde Schuld"}}
private def conflict : ExtentReview := {ordinaryDue with ownLimitation := some exactBounded}
private def limited : ExtentReview := ⟨creditor,.notUnrestrictedAfterReview loanKey .yes,some exactBounded,
  some ⟨sale.key,sale.buyer,"Käuferanspruch aus dem konkret bezeichneten Kaufvertrag KL2","Konkreter Erfüllungsanspruch KL2",.yes⟩⟩

private def courtName := "Nachlassgericht Waldheim"
private def probate : EstateInterimAdministration.ProbateCourt := ⟨courtName,.yes⟩
private def probateContext : EstateInterimAdministration.Estate := ⟨estate.id,estate.description,estate.decedent,estate.estate,
  estate.fallAt,estate.asOf,.yes,.yes⟩
private def sellerScope : EstateInventory.Matter := ⟨probateContext,⟨sale.seller,.yes⟩,probate,"Vollständiger verkaufter Nachlass",.heir,.yes⟩
private def book : EstateInventory.Inventory.Book :=
  let claim : EstateInventory.Inventory.Item := ⟨loanKey.claimId,.liability,.yes,.unknown,.unknown,.unknown⟩
  let asset : EstateInventory.Inventory.Item := ⟨"Nachlassboot",.asset,.yes,.yes,.yes,.yes⟩
  ⟨"Erfasstes Nachlassinventar D42",estate.estate,sellerScope.share,estate.fallAt,[claim,asset],.yes,.yes⟩
private def coveredInventory : InventoryEffect := ⟨loanKey,.seller,sale.seller,sellerScope,book,
  happening "Vollzug der Inventaraufnahme D42" 228,⟨sale.key,book.id,book.share,.yes⟩,.yes,.no⟩
private def afterUnlimited : InventoryEffect := {coveredInventory with liabilityOfOtherSideUnrestrictedForThisAccount := .yes}
private def mislinked : InventoryEffect := {coveredInventory with scope.heir.heir := "Fremde Person",scope.share := "Fremder Anteil"}
private def aliasCompletion : InventoryEffect := {coveredInventory with completed.name := sale.agreedAt.name}
private def byBuyer : InventoryEffect := {
  coveredInventory with
  madeBy := .buyer
  identifiedPreparer := sale.buyer
  scope.heir.heir := sale.buyer
  completed := happening "Erbschaftsinventarisierung durch Käufer nach Kaufabschluss" 440}

private def noticeScope : NotificationScope := ⟨sale.key,courtName,.yes⟩
private def buyerNotice : Notice := ⟨sale.key,.buyer,sale.buyer,courtName,sale.buyer,sale.deed,
  happening "Gerichtseingang Anzeige des Käufers" 371,.yes,.yes⟩
private def sellerNotice : Notice := ⟨sale.key,.seller,sale.seller,courtName,sale.buyer,sale.deed,
  happening "Früherer Gerichtseingang Anzeige der Verkäuferin" 362,.yes,.yes⟩
private def pendingSender : Notice := {sellerNotice with delivery.established := .unknown}
private def notified : NotificationReview := ⟨noticeScope,creditor,some pendingSender,some buyerNotice⟩
private def ownDelivery : NotificationReview := {notified with sellerNotice := some sellerNotice}
private def wrongCourtNotice : NotificationReview := {notified with buyerNotice := some {buyerNotice with court := "Nicht zuständiges Gericht"}}
private def noArrival : NotificationReview := {notified with buyerNotice := none}
private def aliasedNotice : NotificationReview := {ownDelivery with buyerNotice := some {buyerNotice with delivery.name := sellerNotice.delivery.name}}
private def inspection : Inspection := ⟨noticeScope,buyerNotice,"Leandra Schaaf mit glaubhaft gemachtem Interesse",
  happening "Konkret vorliegendes Einsichtsersuchen" 481,.yes⟩
private def unknownInspection : Inspection := {inspection with legallyPlausibleInterestInThisNotice := .unknown}

set_option maxHeartbeats 70000000
set_option maxRecDepth 18000

theorem outside_creditor_keeps_both_liability_paths_despite_private_allocation :
    creditor.outstanding base buyersDebtSource == some ⟨70000,"EUR"⟩ && (protection.buyerLiable base).established &&
    (protection.sellerAlsoLiable base).established && (protection.externalDespiteInternal base).established &&
    (protection.clauseAgainstCreditorIsIneffective base).established && (onWrongDebt.clauseAgainstCreditorIsIneffective base).established false &&
    (afterFullExtinction.buyerLiable base).established false := by decide +kernel

theorem statutory_unrestricted_liability_is_for_the_same_debt_at_sale :
    (ordinaryDue.unrestrictedFromSeller base).established && !(late.unrestrictedFromSeller base).established &&
    (previousDeath.unrestrictedFromSeller base).gaps.any (·.evidence == .disputed) &&
    (foreignRange.unrestrictedFromSeller base).established &&
    (conflict.unrestrictedFromSeller base).gaps.any (·.evidence == .disputed) &&
    (conflict.estateLimited base).gaps.any (·.evidence == .disputed) && (limited.purchaseClaimAsEstateAsset base).established := by decide +kernel

theorem effective_inventory_helps_only_the_correct_other_party_in_limited_scope :
    (coveredInventory.mayBenefitTheOtherSide base creditor).established && (byBuyer.mayBenefitTheOtherSide base creditor).established &&
    (afterUnlimited.mayBenefitTheOtherSide base creditor).established false && (mislinked.mayBenefitTheOtherSide base creditor).established false &&
    (aliasCompletion.mayBenefitTheOtherSide base creditor).gaps.any (·.evidence == .disputed) := by decide +kernel

theorem exact_sale_notice_and_inspection_require_independent_receipt_and_interest :
    (notified.substituted base).established && (notified.promptPerformance base).established &&
    notified.promptAccessTime base == some buyerNotice.delivery.atTime && ownDelivery.promptAccessTime base == some sellerNotice.delivery.atTime &&
    !(wrongCourtNotice.substituted base).established && !(noArrival.promptPerformance base).established &&
    (aliasedNotice.promptPerformance base).gaps.any (·.evidence == .disputed) && (inspection.permits base).established &&
    !(unknownInspection.permits base).established := by decide +kernel

private def row (id desc : String) (results : List (Branch String)) : PackageCase :=
  ⟨"ISCR-" ++ id,desc,results,some estate.asOf,[],
    ["Das Nachlasskonto, die zeitgebundene Beschränkung der Haftung, das genau erfasste Inventar und die tatsächlich zugestellte Anzeige haben jeweils eigene Bezugspunkte."]⟩

def cases : List PackageCase := [
  row "CREDITOR-RETAINS-700-AFTER-PARTIAL-PERFORMANCE" "Nach 300 Euro Teilerfüllung hat der Nachlassgläubiger noch 700 Euro offene Forderung. Käufer und Verkäuferin haften im belegten Ausschnitt. Der vertragliche Innenausgleich ändert die Außenhaftung nicht." (protection.findings base),
  row "CLAUSE-RELATES-TO-AN-UNRELATED-DEBT" "Die unter beiden Vertragspartnern getroffene Vereinbarung betrifft eine fremde Verbindlichkeit." (onWrongDebt.findings base),
  row "DEBT-ALREADY-FULLY-PAID" "Der erfasste Teil der Nachlassverbindlichkeit ist vollständig erfüllt." (afterFullExtinction.findings base),
  row "SELLER-ALREADY-UNRESTRICTED-AT-SALE" "Der vor Kaufabschluss belegte eigene Haftungsgrund führt bei derselben konkreten Forderung zur unbeschränkten Haftung." (ordinaryDue.findings base),
  row "SELLER-UNRESTRICTED-ONLY-AFTER-CONCLUSION" "Der einzig vorliegende Haftungsgrund wurde erst nach Abschluss des Kaufs verwirklicht." (late.findings base),
  row "INVALID-UNRESTRICTED-LIABILITY-DATE-BEFORE-DEATH" "Der für den ausgeführten Erbfall angegebene Haftungseintritt soll vor dem Erbfall liegen. Beide Daten sind positiv dokumentiert." (previousDeath.findings base),
  row "SAME-CLAIM-WITH-CONFLICTING-LIABILITY-PROOFS" "Die konkrete Forderung wird zugleich als unbeschränkt und mit gültiger Begrenzung der Käuferhaftung ausgewiesen." (conflict.findings base),
  row "PARTICULAR-PURCHASE-CLAIM-IS-AN-ESTATE-ASSET" "Die Käuferhaftung ist für die bestimmte Schuld auf die Erbschaft beschränkt. Ein konkret bestimmter Anspruch aus genau diesem Kauf gehört im gesetzlichen Wirkungsumfang dazu." (limited.findings base),
  row "SELLERS-INVENTORY-CAN-BENEFIT-BUYER" "Die Verkäuferin hat das ordnungsgemäße Inventar des genau verkauften Nachlasses errichtet. Der Käufer haftet im geprüften Ausschnitt beschränkt." [coveredInventory.finding base creditor],
  row "BUYERS-INVENTORY-CAN-BENEFIT-SELLER" "Das genau zugeordnete Inventar hat der Käufer nach Vertragsschluss wirksam errichtet. Die andere Vertragspartei haftet in diesem Ausschnitt beschränkt." [byBuyer.finding base creditor],
  row "UNRESTRICTED-OTHER-SIDE-DOES-NOT-USE-INVENTORY" "Der andere Teil haftet für die konkrete Verbindlichkeit unbeschränkt." [afterUnlimited.finding base creditor],
  row "INVENTORY-FOR-A-DIFFERENT-HEIR-AND-SHARE" "Das bezeichnete Inventarverfahren betrifft tatsächlich eine andere Person und einen anderen Erbteil." [mislinked.finding base creditor],
  row "TIMELY-BUYERS-NOTICE-SUBSTITUTES" "Die Verkäuferanzeige bleibt offen. Der Käufer zeigt den genau bezeichneten Vertrag und seinen Namen unverzüglich dem zuständigen Gericht an." (notified.findings base),
  row "TWO-VERIFIED-RECEIPTS-PRESERVE-EARLIEST-TIMELY-RECEIPT" "Eigene Verkäuferanzeige und spätere Käuferanzeige sind wirksam. Der erste tatsächlich unverzügliche Eingang ist als Zeitpunkt ausweisbar." (ownDelivery.findings base),
  row "BUYERS-NOTICE-GOES-TO-ANOTHER-COURT" "Der Käufer sendet eine Anzeige über genau diesen Vertrag an das für den Fall ausdrücklich andere Gericht." (wrongCourtNotice.findings base),
  row "UNCONFIRMED-RECEIPT-OF-THE-ONLY-NOTICE" "Die eigene Nachricht ist zugeordnet, der Eingang beim zuständigen Gericht ist ungeklärt." (noArrival.findings base),
  row "CONFLICTING-NOTIFICATION-EVENT-IDENTITIES" "Zwei beim Nachlassgericht eingegangene Anzeigen sind unter derselben Ereigniskennung mit verschiedenen Zeiten geführt." (aliasedNotice.findings base),
  row "COURT-INSPECTION-OF-THE-EXACT-NOTICE" "Die konkret bezeichnete Person verlangt Einsicht in die beim Gericht vorliegende Anzeige und macht ein rechtliches Interesse für genau diese Anzeige glaubhaft." [inspection.finding base],
  row "INSPECTION-WITH-UNASSESSED-LEGAL-INTEREST" "Das konkrete Ersuchen ist gestellt. Das hierfür geltend gemachte rechtliche Interesse wurde noch nicht rechtlich eingeordnet." [unknownInspection.finding base]]

end Examples

def package : Package := ⟨"inheritance-sale-creditor-protection","Außenhaftung, Nachlassinventar, Anzeige und Einsicht nach dem Erbschaftskauf",Examples.cases⟩

end GermanLegalLean.BGB.InheritanceSaleCreditorProtection
