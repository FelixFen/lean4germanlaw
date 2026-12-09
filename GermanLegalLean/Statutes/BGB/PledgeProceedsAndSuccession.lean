import GermanLegalLean.Statutes.BGB.OrdinaryPledgeSaleEffects
import GermanLegalLean.Statutes.BGB.AssignmentConsequences
import GermanLegalLean.Statutes.BGB.MortgageRealizationAndRedemption
import GermanLegalLean.Statutes.BGB.PerformancePlaceAndTime

namespace GermanLegalLean.BGB.PledgeProceedsAndSuccession

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)
open MortgageOwnerSatisfaction (SettlementMethod)
open OrdinaryPledgeSaleEffects (Sale Review Variation)
open OrdinaryPledgeSaleCompletion (SaleTerms PaymentReview InvocationLedger AuctionRunningAtInvocation)
open OrdinaryPledgeSaleProcedure (ProposedSale)
open PledgeIncidentsAndCare (PledgeAt PledgeKey)
open AssignmentConsequences (TransferRef)
open ClaimReleaseAndAssignment (PartRef)

abbrev applicationSource := "bgb.1247.1.proceeds-due-to-pledgee-count-as-satisfaction-by-owner"
abbrev substitutionSource := "bgb.1247.2.residual-proceeds-replace-pledge"
abbrev ownershipAppearanceSource := "bgb.1248.1.pledgor-deemed-owner-for-pledgee-in-sale"
abbrev knowledgeExceptionSource := "bgb.1248.1.known-lack-of-ownership-excludes-deeming"
abbrev personAtRiskSource := "bgb.1249.1.person-at-risk-of-losing-right-may-satisfy"
abbrev debtorPermissionSource := "bgb.1249.1.redemption-available-when-debtor-may-perform"
abbrev redemptionDepositSource := "bgb.1249.2.corresponding-268-2-satisfaction-by-deposit"
abbrev redemptionSetoffSource := "bgb.1249.2.corresponding-268-2-satisfaction-by-setoff"
abbrev redemptionTransferSource := "bgb.1249.2.corresponding-268-3-transfer-in-satisfied-share"
abbrev protectBalanceSource := "bgb.1249.2.corresponding-268-3-no-prejudice-to-creditor"
abbrev pledgeFollowsSource := "bgb.1250.1.1.pledge-follows-transferred-claim"
abbrev aloneSource := "bgb.1250.1.2.pledge-cannot-be-transferred-alone"
abbrev waiverSource := "bgb.1250.2.1.pledge-extinguished-by-exclusion-at-transfer"
abbrev deliveryDemandSource := "bgb.1251.1.1.new-pledgee-may-demand-delivery-from-former"
abbrev dutySuccessionSource := "bgb.1251.2.1.possession-triggers-succession-in-duties-to-pledgor"
abbrev formerSuretySource := "bgb.1251.2.2.former-pledgee-liable-like-surety-without-prior-enforcement-defense"
abbrev successorByLawSource := "bgb.1251.2.3.no-former-pledgee-liability-on-statutory-transfer"
abbrev mandatoryAssignmentSource := "bgb.1251.2.3.no-former-pledgee-liability-on-legally-required-assignment"

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def order (a b : Observation) (rel : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (rel x y)
  | .disputed, _ | _, .disputed => fact label .disputed refs
  | .absent, _ | _, .absent => fact label .no refs
  | _, _ => gap label refs

private def branch (id : String) (refs : List String) (subject result : String) (g : Guard)
    (when : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, g, if g.established then when else none⟩

private def selected (xs : List (Branch String)) (id : String) (refs : List String) : Guard :=
  (xs.find? (·.id == id)).map (·.guard) |>.getD (gap s!"Anschlussprüfung {id} fehlt" refs)

private def saleBase (s : Sale) (refs : List String) : Guard := .all [
  s.record.authority.security.pledge.context.object.thing.identified,
  .check "Bezeichnet sind Pfandsache, Verwertung, Kauf, Käufer und auftretender Pfandgläubiger"
    (!s.key.id.isEmpty && !s.record.plan.isEmpty && !s.purchase.isEmpty && !s.buyer.isEmpty && !s.seller.isEmpty),
  s.when.seen s.asOf "Der konkrete als Pfandverkauf bezeichnete Verwertungsvorgang ist tatsächlich eingetreten" refs,
  fact "Die Sache wurde in der konkreten Verwertung als Pfand verkauft" s.soldAsPledgeInThisTransaction refs,
  fact "Der festgestellte Kaufvorgang betrifft genau diese Sache und diesen Erwerber" s.actualSaleOfThisThingToThisBuyer refs]

structure CreditedPrice where
  sale : OrdinaryPledgeSaleCompletion.CompletedSale
  terms : SaleTerms
  payment : PaymentReview
  invocation : InvocationLedger
  running : List AuctionRunningAtInvocation := []
  deriving Repr

inductive ProceedsBasis where
  | received (principalSale : String) (money : PledgeProtectionAndSubstitution.SaleProceeds)
  | purchasePrice (evidence : CreditedPrice)
  | unknown | disputed
  deriving Repr

private def ProceedsBasis.check (r : ProceedsBasis) (s : Sale) (pool : Money) (accountedAt : Observation) : Guard :=
  let refs := [applicationSource, substitutionSource]
  match r with
  | .received purchase funds =>
    if purchase != s.purchase || funds.pledge != s.key || funds.sale != s.record.plan then
      gap "Tatsächlicher Erlös desselben Kaufs und derselben Pfandverwertung" refs
    else .all [.check "Der eingegangene Erlös ist eindeutig bezeichnet und entspricht dem abgerechneten Teilbetrag"
        (!funds.id.isEmpty && funds.amount == pool && pool.positive && s.price.positive &&
          pool.currencyUnit == s.price.currencyUnit && pool.units ≤ s.price.units),
      funds.received.seen s.asOf "Tatsächlicher Eingang des genau bezeichneten Erlöses" refs,
      order s.when funds.received Moment.noLaterThan "Der hier abgerechnete tatsächlich erlangte Erlös stammt aus dem festgestellten Verkauf" refs,
      order funds.received accountedAt Moment.noLaterThan "Erlös war zu dieser Abrechnung bereits eingegangen" refs,
      fact "Der Betrag ist dem Verwertungserlös dieses Verkaufs tatsächlich und rechtlich zugeordnet" funds.attributedToThisSale refs]
  | .purchasePrice d =>
    let c := d.sale
    if c.context.key != s.key || c.context.plan != s.record.plan || c.purchase != s.purchase || c.purchaser != s.buyer || c.creditor != s.seller then
      gap "Kaufpreisempfang oder Kaufpreisfiktion für genau diese Veräußerung und diesen Käufer" refs
    else
      let results := OrdinaryPledgeSaleCompletion.purchasePriceRules c d.terms d.payment d.invocation d.running
      let stage (id : String) : Guard :=
        match results.find? (·.id == id) with
        | none => gap "Zeitpunkt der konkreten Kaufpreisempfangsgrundlage" refs
        | some b =>
          let timing : Guard := match b.eventAt, tick accountedAt with
            | some receiptAt, some reviewAt => Guard.check "Tatsächlicher oder gesetzlich maßgeblicher Preisempfang liegt bei der Abrechnung bereits vor" (receiptAt ≤ reviewAt)
            | _, _ => gap "Zeitvergleich zwischen Kaufpreisempfang und Abrechnung" refs
          .all [b.guard, timing]
      .all [.check "Es geht um einen einzigen, ungekürzten Kaufpreis desselben Kaufs" (c.price == s.price && c.price == pool && pool.positive),
        order c.completedAt s.when same "Kaufpreisbeleg betrifft denselben tatsächlichen Verkaufszeitpunkt" refs,
        .any (["1238-actual-price-receipt-independently-established", "1238-receipt-deemed-for-sale-without-mandatory-terms",
          "1238-receipt-deemed-after-nonpayment-and-omitted-timely-invocation", "1239-price-deemed-received-on-award-to-pledgee"].map stage)]
  | .unknown => gap "Eingegangener oder rechtlich als empfangen geltender Erlös für diesen Kauf" refs
  | .disputed => fact "Rechtlich zugeordneter Erlös für diese Veräußerung ist streitig" .disputed refs

inductive RealizationBasis where
  | ordinary (review : Review) (variation : Variation)
  | independentlyAssessed (eligibleProceedsFromThisRealization : Evidence)
  | unknown | disputed
  deriving Repr

private def RealizationBasis.check (r : RealizationBasis) (s : Sale) : Guard :=
  let refs := [applicationSource, substitutionSource]
  match r with
  | .ordinary review variation => selected (OrdinaryPledgeSaleEffects.procedureEffects s review variation)
      "1242-lawful-pledge-realization-under-checked-requirements" refs
  | .independentlyAssessed e => fact "Der konkrete Erlös ist nach selbständiger Prüfung für Berichtigung und gesetzliche Erlösersetzung rechtlich geeignet" e refs
  | .unknown => gap "Rechtlich für § 1247 geeignete Pfandverwertung" refs
  | .disputed => fact "Rechtliche Eignung des konkreten Erlöses für § 1247 ist streitig" .disputed refs

structure AllocatedProceeds where
  pledge : PledgeKey
  purchase : String
  creditor : String
  claim : String
  assessedAt : Observation
  pool : Money
  outstandingClaim : Money
  creditorEntitlementMax : Money
  distributionAndSecuredScopeDetermined : Evidence := .unknown
  identifiedOwnerBeforeDisposal : Evidence := .unknown
  deriving Repr

structure Shares where
  forSatisfaction : Nat
  replacement : Nat
  deriving BEq, DecidableEq, Repr

def split (proceeds entitled : Nat) : Shares :=
  let forSatisfaction := min proceeds entitled
  ⟨forSatisfaction, proceeds - forSatisfaction⟩

theorem splitConservesTheSingleProceedsPool (proceeds entitled : Nat) :
    (split proceeds entitled).forSatisfaction + (split proceeds entitled).replacement = proceeds := by
  change min proceeds entitled + (proceeds - min proceeds entitled) = proceeds
  rw [Nat.add_comm]
  exact Nat.sub_add_cancel (Nat.min_le_left proceeds entitled)

private def AllocatedProceeds.valid (l : AllocatedProceeds) (s : Sale) : Guard :=
  let refs := [applicationSource, substitutionSource]
  if l.pledge != s.key || l.purchase != s.purchase || l.claim != s.record.authority.claim then
    gap "Erlösabrechnung und gesicherte Forderung aus genau diesem Kauf" refs
  else if l.creditor != s.seller then
    gap "Pfandgläubigerstellung der für die Abrechnung angegebenen Person bei genau dieser Veräußerung oder eigener Beleg ihres späteren Rechtsübergangs" refs
  else .all [order s.record.authority.security.atTime s.when same
      "Die dem Erlös zugeordnete Pfandgläubigerstellung ist am Verkaufstag geprüft" refs,
    s.record.authority.security.guard refs,
    l.assessedAt.seen s.asOf "Zeitpunkt der rechtlich festgestellten Erlöszuordnung" refs,
    .check "Erlös, offener Forderungsbetrag und der rechtlich gebührende Höchstbetrag sind in derselben Einheit bestimmt"
      (l.pool.positive && l.pool.currencyUnit == l.outstandingClaim.currencyUnit && l.pool.currencyUnit == l.creditorEntitlementMax.currencyUnit),
    .check "Der rechtlich zugewiesene Höchstbetrag übersteigt die konkrete offene Forderung nicht"
      (l.creditorEntitlementMax.units ≤ l.outstandingClaim.units),
    fact "Betrag, Anspruchsumfang und gegebenenfalls entgegenstehende Rechte sind für die konkrete Abrechnung rechtlich geprüft"
      l.distributionAndSecuredScopeDetermined refs]

inductive ReplacementKind where
  | receivedMoney | identifiedClaimOrOtherAsset | unknown | disputed
  deriving Repr

structure ReplacementAsset where
  pledge : PledgeKey
  purchase : String
  id : String
  amount : Money
  existsAt : Observation
  kind : ReplacementKind
  isLegallyIdentifiedAsThisPartOfTheProceeds : Evidence := .unknown
  deriving Repr

private def ReplacementAsset.matchesPool (r : ReplacementAsset) (s : Sale) (l : AllocatedProceeds) (amount : Nat) : Guard :=
  let refs := [substitutionSource]
  if r.pledge != s.key || r.purchase != s.purchase then gap "Ersatzgegenstand gerade aus diesem Verkauf" refs
  else .all [.check "Der konkrete Vermögensgegenstand ist eindeutig bezeichnet und entspricht dem verbleibenden Erlös"
      (!r.id.isEmpty && r.amount == ⟨amount, l.pool.currencyUnit⟩),
    r.existsAt.seen s.asOf "Zeitpunkt, zu dem der bezeichnete Ersatzgegenstand tatsächlich oder rechtlich vorhanden ist" refs,
    order s.when r.existsAt Moment.noLaterThan "Der konkrete Gegenstand stammt aus dem geprüften Verkauf" refs,
    order r.existsAt l.assessedAt Moment.noLaterThan "Der konkret bezeichnete Gegenstand besteht bei dieser Abrechnung" refs,
    fact "Dieser konkrete Gegenstand ist dem ungebundenen Anteil am Erlös rechtlich zugeordnet"
      r.isLegallyIdentifiedAsThisPartOfTheProceeds refs,
    match r.kind with
    | .receivedMoney | .identifiedClaimOrOtherAsset => .top
    | .unknown => gap "Identität des an die Stelle des Pfandes tretenden Erlösgegenstands" refs
    | .disputed => fact "Rechtlich identifizierter Erlösgegenstand ist streitig" .disputed refs]

def proceedsRules (s : Sale) (legal : RealizationBasis) (source : ProceedsBasis) (l : AllocatedProceeds)
    (asset : Option ReplacementAsset := none) : List (Branch String) :=
  let refs := [applicationSource, substitutionSource]
  let found := Guard.all [saleBase s refs, legal.check s, l.valid s, source.check s l.pool l.assessedAt]
  let shares := split l.pool.units l.creditorEntitlementMax.units
  let owner := Guard.all [.check "Für die Tilgungszurechnung ist der rechtlich maßgebliche Eigentümer bezeichnet" !s.ownerBeforeSale.isEmpty,
    fact "Dies war bei der Veräußerung der Pfandsache die maßgebliche Eigentümerperson" l.identifiedOwnerBeforeDisposal [applicationSource]]
  let due := Guard.all [found, .check "Ein positiver rechtlich zugewiesener Erlösanteil steht zur Befriedigung bereit" (shares.forSatisfaction > 0)]
  let surplus := Guard.all [found, .check "Nach der Befriedigung verbleibt ein positiver Erlösrest" (shares.replacement > 0)]
  let replacement := match asset with
    | none => gap "Bestimmter tatsächlich oder rechtlich vorhandener Gegenstand des Erlösrests" [substitutionSource]
    | some asset => asset.matchesPool s l shares.replacement
  [branch "1247-entitled-proceeds-portion-counts-towards-the-secured-claim" [applicationSource] l.claim
    s!"Vom festgestellten Erlös gebühren {l.creditor} {shares.forSatisfaction} {l.pool.currencyUnit} zu seiner Befriedigung aus dem Pfand."
    due (tick l.assessedAt),
   branch "1247-claim-discharge-attributed-to-the-owner-only-in-the-entitled-share" [applicationSource] l.claim
    s!"Die Forderung gilt in Höhe von {shares.forSatisfaction} {l.pool.currencyUnit} als von {s.ownerBeforeSale} berichtigt. Ein unmittelbarer Zahlungsvorgang dieser Person ist hierfür keine Voraussetzung."
    (.all [due, owner]) (tick l.assessedAt),
   branch "1247-residual-proceeds-remain-for-statutory-substitution" [substitutionSource] s.purchase
    s!"Vom einmal berücksichtigten Erlös verbleiben {shares.replacement} {l.pool.currencyUnit} außerhalb des dem Pfandgläubiger zur Befriedigung gebührenden Teils."
    surplus (tick l.assessedAt),
   branch "1247-specific-residual-asset-takes-the-pledges-place" [substitutionSource] (asset.map (·.id) |>.getD s.purchase)
    s!"Der bezeichnete Vermögensgegenstand in Höhe des verbleibenden Erlöses von {shares.replacement} {l.pool.currencyUnit} tritt an die Stelle der Pfandsache."
    (.all [surplus, replacement]) (tick l.assessedAt)]

structure OwnershipAppearance where
  pledge : PledgeKey
  purchase : String
  pledgor : String
  beneficiary : String
  examined : Observation
  materialOwnershipOfThePledgor : Evidence := .unknown
  beneficiaryKnowsPledgorIsNotOwner : Evidence := .unknown
  beneficiaryWasGrosslyNegligent : Evidence := .unknown
  deriving Repr

def ownershipAppearanceRules (s : Sale) (f : OwnershipAppearance) : List (Branch String) :=
  let refs := [ownershipAppearanceSource, knowledgeExceptionSource]
  let identity := Guard.all [saleBase s refs,
    .check "Die Eigentümerbehandlung betrifft den konkreten Verpfänder und begünstigt nur den beteiligten Pfandgläubiger"
      (f.pledge == s.key && f.purchase == s.purchase && f.pledgor == s.record.pledgor && !f.pledgor.isEmpty &&
        f.beneficiary == s.seller),
    fact "Die bezeichnete Person ist der Verpfänder für dieses Pfand und diesen Verkauf" s.record.pledgorForThisSecurity refs,
    order s.record.authority.security.atTime s.when same "Pfandgläubigerstellung ist auf den konkreten Verkaufszeitpunkt bezogen" refs,
    s.record.authority.security.guard refs,
    order f.examined s.when same "Untersucht wird der konkrete Kenntnisstand bei genau diesem Verkauf" refs]
  let inconsistent := f.materialOwnershipOfThePledgor == .yes && f.beneficiaryKnowsPledgorIsNotOwner == .yes
  let knows := if inconsistent then fact "Eigentums- und Kenntnisbeleg widersprechen sich im selben Verkauf" .disputed refs
    else fact "Der Pfandgläubiger wusste beim Verkauf, dass der Verpfänder kein Eigentümer war" f.beneficiaryKnowsPledgorIsNotOwner refs
  [branch "1248-pledgor-treated-as-owner-for-this-pledgee-in-this-sale" [ownershipAppearanceSource] f.pledgor
    s!"Für genau diesen Verkauf wird {f.pledgor} zugunsten von {f.beneficiary} als Eigentümer behandelt."
    (.all [identity, .deny knows]) (tick s.when),
   branch "1248-actual-knowledge-excludes-the-sale-specific-deeming" [knowledgeExceptionSource] f.pledgor
    "Der Pfandgläubiger kann die auf diesen Verkauf beschränkte Eigentümerbehandlung wegen seiner positiven Kenntnis nicht in Anspruch nehmen."
    (.all [identity, knows]) (tick s.when),
   branch "1248-gross-negligence-is-independently-recorded" [knowledgeExceptionSource] f.beneficiary
    "Grobe Fahrlässigkeit des Pfandgläubigers bei der Ermittlung der Eigentumslage ist als eigener Sachverhaltsbefund angegeben."
    (.all [identity, fact "Der Pfandgläubiger hat die Eigentumslage grob fahrlässig verkannt"
      f.beneficiaryWasGrosslyNegligent refs]) (tick s.when),
   branch "1248-actual-title-is-an-independent-question" [ownershipAppearanceSource] f.pledgor
    "Das wirkliche Eigentum der angegebenen Person bei diesem Verkauf ist eigenständig belegt."
    (.all [identity, fact "Rechtlich eindeutig geprüftes wirkliches Eigentum des Verpfänders"
      (if inconsistent then .disputed else f.materialOwnershipOfThePledgor) refs]) (tick s.when)]

inductive PerformancePermission where
  | exact (claim debtor creditor : String) (examined : Observation) (permitted : Evidence)
  | timeRules (timing : PerformancePlaceAndTime.TimeFacts) (noIndependentLegalRestriction : Evidence)
  | unknown | disputed
  deriving Repr

structure Redemption where
  security : PledgeAt
  activation : MovablePledges.SecuredClaimActivation
  sale : String
  redeemer : String
  right : String
  rightBelongsToRedeemerOnExactThing : Evidence := .unknown
  rightWouldBeLostThroughThisRealization : Evidence := .unknown
  concreteSaleRemainsProspective : Evidence := .unknown
  debtorMayPerform : PerformancePermission := .unknown
  deriving Repr

def Redemption.claim (x : Redemption) : String := x.security.pledge.claim.id
def Redemption.debtor (x : Redemption) : String := x.security.pledge.claim.debtor
def Redemption.asOf (x : Redemption) : Moment := x.security.pledge.context.asOf

private def PerformancePermission.applies (g : PerformancePermission) (x : Redemption) : Guard :=
  let refs := [debtorPermissionSource, PerformancePlaceAndTime.permittedEarly]
  match g with
  | .exact claim debtor creditor examined permitted =>
    if claim != x.claim || debtor != x.debtor || creditor != x.security.holder then
      gap "Leistungsbefugnis des Schuldners gerade dieser zu befriedigenden Forderung" refs
    else
      let mark := order examined x.security.atTime same "Leistungsbefugnis ist für die konkrete Zeit der Drittbefriedigung geprüft" refs
      if mark.established false then gap "Leistungsbefugnis zum hierfür maßgeblichen Zeitpunkt" refs
      else .all [mark, fact "Schuldner darf die konkret geschuldete Leistung zu diesem Zeitpunkt bewirken" permitted refs]
  | .timeRules f noRestriction =>
    let c := f.case
    if c.key.obligation != x.claim || c.key.debtor != x.debtor || c.key.creditor != x.security.holder then
      gap "Leistungszeitprüfung nach § 271 muss genau diese Forderung zwischen diesen Beteiligten betreffen" refs
    else
      match tick x.security.atTime with
      | none => gap "Zeitbezug der Leistungsbefugnis des Schuldners" refs
      | some t =>
        if t > c.asOf then gap "Geprüfte Leistungszeitdaten reichen bis zum konkreten Ablösungstag" refs
        else
          let dated := { f with case := { c with asOf := t } }
          let timings := dated.rules
          let alreadyDue := match dated.dueAt with
            | some atTime => .check "Die gewöhnliche Leistungszeit ist bei der Ablösung schon erreicht" (atTime ≤ t)
            | none => gap "Leistungszeit ist für diese Forderung rechtlich abschließend bestimmt" refs
          .all [dated.case.scope debtorPermissionSource,
            .any [alreadyDue, selected timings "debtor-may-perform-immediately" refs,
              selected timings "debtor-may-perform-before-fixed-time" refs],
            fact "Andere rechtliche Hindernisse der Leistung sind für diese Zeit ausgeschlossen" noRestriction refs]
  | .unknown => gap "Ob der Schuldner bei der konkreten Drittbefriedigung bereits leisten darf" refs
  | .disputed => fact "Leistungsbefugnis des Schuldners bei Ablösung ist streitig" .disputed refs

private def Redemption.rightAtRisk (x : Redemption) : Guard :=
  let refs := [personAtRiskSource]
  .all [x.security.secures x.activation refs,
    .check "Verwertung, bedrohtes eigenes Recht und ablösende Person sind konkret bezeichnet"
      (!x.sale.isEmpty && !x.right.isEmpty && !x.redeemer.isEmpty && x.redeemer != x.security.holder),
    fact "Ein durch den konkret bevorstehenden Verkauf möglicherweise erlöschendes Recht gehört zur Zeit der Prüfung dem Ablösenden"
      x.rightBelongsToRedeemerOnExactThing refs,
    fact "Das eigene Recht an der Sache ginge gerade durch diese Veräußerung rechtlich verloren"
      x.rightWouldBeLostThroughThisRealization refs,
    fact "Die konkret drohende Veräußerung mit Verlust dieses Rechts steht noch bevor" x.concreteSaleRemainsProspective refs]

private def Redemption.entitled (x : Redemption) : Guard := .all [x.rightAtRisk, x.debtorMayPerform.applies x]

structure RedemptionPayment where
  pledge : PledgeKey
  sale : String
  transaction : String
  claim : String
  redeemer : String
  creditor : String
  actual : Observation
  paid : Money
  outstandingImmediatelyBeforePayment : Money
  creditedToExactlyThisClaimAndShare : Evidence := .unknown
  priorOutstandingLegallyEstablished : Evidence := .unknown
  method : SettlementMethod := .unknown
  validPersonalClaimAgainstNamedDebtor : Evidence := .unknown
  deriving Repr

private def RedemptionPayment.mode (d : RedemptionPayment) (x : Redemption) : Guard :=
  match d.method with
  | .performance effective => fact "Die tatsächlich bewirkte Leistung befriedigt diesen Gläubiger"
    effective [personAtRiskSource, redemptionTransferSource]
  | .deposit office permissible completed liberating =>
    let refs := [redemptionDepositSource, MortgageRealizationAndRedemption.depositSource]
    .all [.check "Zuständige Hinterlegungsstelle konkret bezeichnet" !office.isEmpty,
      fact "Ein rechtlich geeigneter Gegenstand wurde für diesen Gläubiger bei der zuständigen Stelle hinterlegt" permissible refs,
      fact "Hinterlegung ist für genau diesen Betrag tatsächlich bewirkt" completed refs,
      fact "Die konkrete Hinterlegung wirkt für die festgestellte Forderung befreiend" liberating refs]
  | .setoff counter holder opponent permissible pronounced legalStart =>
    let refs := [redemptionSetoffSource, MortgageRealizationAndRedemption.setoffSource]
    .all [.check "Gegenforderung steht gerade dem Ablösenden gegen den zu befriedigenden Pfandgläubiger zu"
        (!counter.isEmpty && counter != x.claim && holder == x.redeemer && opponent == x.security.holder),
      fact "Die Aufrechnungslage trägt im geprüften Betrag die Befriedigung des Pfandgläubigers" permissible refs,
      fact "Aufrechnung ist für die konkret geprüfte Forderung rechtswirksam erklärt" pronounced refs,
      order legalStart d.actual Moment.noLaterThan "Aufrechnungslage bestand spätestens bei ihrer Erklärung" refs]
  | .unknown => gap "Weg und Befreiungswirkung des Ablösungsvorgangs" [redemptionTransferSource]
  | .disputed => fact "Weg oder Befreiungswirkung des Ablösungsvorgangs ist streitig" .disputed [redemptionTransferSource]

private def RedemptionPayment.completed (d : RedemptionPayment) (x : Redemption) : Guard :=
  let refs := [personAtRiskSource, debtorPermissionSource, redemptionTransferSource]
  if d.pledge != x.security.key || d.sale != x.sale || d.claim != x.claim || d.redeemer != x.redeemer || d.creditor != x.security.holder then
    gap "Drittleistung an denselben Pfandgläubiger auf dieselbe Forderung vor derselben konkret drohenden Veräußerung" refs
  else .all [x.entitled,
    .check "Tatsächlicher Befriedigungsvorgang ist bezeichnet" !d.transaction.isEmpty,
    d.actual.seen x.asOf "Tatsächliche Ablösung des Pfandgläubigers" refs,
    order d.actual x.security.atTime same "Befriedigung und Ablösungsbefugnis beziehen sich auf dieselbe Zeitmarke" refs,
    .check "Der angerechnete Betrag ist positiv und übersteigt den offenen Betrag in derselben Geldeinheit nicht"
      (d.paid.positive && d.outstandingImmediatelyBeforePayment.positive && d.paid.currencyUnit == d.outstandingImmediatelyBeforePayment.currencyUnit &&
       d.paid.units ≤ d.outstandingImmediatelyBeforePayment.units),
    fact "Der rechtlich maßgebliche offene Forderungsbetrag unmittelbar vor der Befriedigung steht fest" d.priorOutstandingLegallyEstablished refs,
    fact "Der Betrag ist im geltend gemachten Umfang auf diese konkrete Forderung anzurechnen" d.creditedToExactlyThisClaimAndShare refs,
    d.mode x]

def redemptionRules (x : Redemption) (payment : Option RedemptionPayment := none) : List (Branch String) :=
  let when := tick x.security.atTime
  let refs := [personAtRiskSource, debtorPermissionSource]
  let standing := branch "1249-owner-of-threatened-right-may-satisfy-when-debtor-may-perform" refs x.redeemer
    "Der konkrete Rechtsinhaber darf den Pfandgläubiger befriedigen, weil der bevorstehende Pfandverkauf sein Recht aufheben würde und der Schuldner bereits leisten darf."
    x.entitled when
  let detailed := match payment with
    | none => []
    | some d =>
      let actual := tick d.actual
      let completed := d.completed x
      let transition := Guard.all [completed,
        .check "Persönlicher Schuldner ist als vom leistenden Dritten verschiedene Person bestimmt"
          (!x.debtor.isEmpty && x.debtor != x.redeemer),
        fact "Die konkret bezeichnete Forderung besteht rechtlich gegen gerade diesen persönlichen Schuldner"
          d.validPersonalClaimAgainstNamedDebtor [redemptionTransferSource]]
      let (deposit, setoff, setoffStart) := match d.method with
        | .deposit .. => (Guard.top, Guard.bottom, none)
        | .setoff _ _ _ _ _ first => (Guard.bottom, Guard.top, tick first)
        | .disputed => let g := fact "Befriedigungsart streitig" .disputed [redemptionDepositSource, redemptionSetoffSource]
                       (g, g, none)
        | .unknown => let g := gap "Befriedigungsart bleibt offen" [redemptionDepositSource, redemptionSetoffSource]
                      (g, g, none)
        | .performance .. => (Guard.bottom, Guard.bottom, none)
      let remaining := d.outstandingImmediatelyBeforePayment.units - d.paid.units
      [branch "1249-third-party-satisfaction-in-proven-amount" refs x.claim
        s!"Der gefährdete Rechtsinhaber hat den Pfandgläubiger im Umfang von {d.paid.units} {d.paid.currencyUnit} befriedigt."
        completed actual,
       branch "1249-effective-redemption-through-deposit" [redemptionDepositSource] x.claim
        "Der Pfandgläubiger wurde durch die konkret bewirkte und befreiende Hinterlegung befriedigt."
        (.all [completed, deposit]) actual,
       branch "1249-effective-redemption-through-setoff" [redemptionSetoffSource] x.claim
        "Der Pfandgläubiger wurde durch die wirksam erklärte Aufrechnung mit der Gegenforderung des Ablösenden befriedigt."
        (.all [completed, setoff]) actual,
       branch "1249-setoff-has-separate-established-legal-start" [redemptionSetoffSource] x.claim
        "Die für die Aufrechnung maßgebliche Rechtswirkung ist zeitlich getrennt von der Ausübung bei der Ablösung angegeben."
        (.all [completed, setoff]) setoffStart,
       branch "1249-statutory-claim-transfer-only-in-satisfied-share" [redemptionTransferSource] x.claim
        s!"Die konkrete Forderung gegen {x.debtor} geht im befriedigten Umfang von {d.paid.units} {d.paid.currencyUnit} auf {x.redeemer} über."
        transition actual,
       branch "1249-residual-creditors-claim-protected-from-prejudice" [protectBalanceSource] x.claim
        s!"Der Forderungsübergang kann nicht zum Nachteil des Pfandgläubigers in Höhe der verbliebenen {remaining} {d.paid.currencyUnit} geltend gemacht werden."
        (.all [transition, .check "Ein rechtlich offener Rest verbleibt" (remaining > 0)]) actual]
  standing :: detailed

structure StatutoryTransition where
  ref : TransferRef
  legalGround : String
  acquiredAt : Observation
  claimTransitionsByThisLegalGround : Evidence := .unknown
  deriving Repr

structure ObligationToAssign where
  ref : TransferRef
  examinedAt : Observation
  obligationFollowsFromStatuteForThisAssignment : Evidence := .unknown
  deriving Repr

inductive ClaimTransfer where
  | assignment (facts : AssignmentConsequences.Facts) (legallyRequired : Option ObligationToAssign := none)
  | statutory (facts : StatutoryTransition)
  | unknown | disputed
  deriving Repr

inductive PledgeExclusion where
  | noneProved (absenceLegallyEstablished : Evidence)
  | reviewed (proof : AssignmentConsequences.PledgeExclusion)
  | unknown | disputed
  deriving Repr

structure Succession where
  prior : PledgeAt
  activation : MovablePledges.SecuredClaimActivation
  ref : TransferRef
  transfer : ClaimTransfer
  pledgeExclusion : PledgeExclusion := .unknown
  transferredShareIsThePreciselySecuredInterestChecked : Evidence := .unknown
  deriving Repr

def Succession.asOf (s : Succession) : Moment := s.prior.pledge.context.asOf
def Succession.key (s : Succession) : PledgeKey := s.prior.key
def Succession.claim (s : Succession) : String := s.ref.target.claim.id
def Succession.pledgor (s : Succession) : String := s.prior.pledge.context.pledgor
def Succession.when (s : Succession) : Observation := s.prior.atTime

private def Succession.samePartiesAndClaim (s : Succession) (refs : List String) : Guard := .all [
  .check "Übertragene Forderung, bestimmter Umfang, Altgläubiger, Neugläubiger und Pfand sind der konkreten Verfügung zugeordnet"
    (!s.ref.disposition.isEmpty && !s.ref.acquirer.isEmpty && s.ref.acquirer != s.ref.former && s.ref.former == s.prior.holder &&
      s.claim == s.prior.pledge.claim.id && s.ref.target.claim.debtor == s.prior.pledge.claim.debtor),
  fact "Die konkret bezeichnete Sicherung deckt genau den für die Übertragung geprüften Forderungsumfang"
    s.transferredShareIsThePreciselySecuredInterestChecked refs]

private def Succession.claimOperates (s : Succession) : Guard :=
  let refs := [pledgeFollowsSource, AssignmentConsequences.pledgeSource]
  match s.transfer with
  | .assignment f _ =>
    if f.ref != s.ref then gap "Die Abtretung muss dieselbe Forderung und dieselben Gläubiger betreffen" refs
    else .all [f.operates pledgeFollowsSource,
      match f.transferAt, tick s.when with
      | some a, some b => .check "Belegte Abtretung betrifft die maßgebliche Zeitmarke der akzessorischen Übertragung" (a == b)
      | _, _ => gap "Die Abtretung ist für den konkreten Zeitpunkt des Pfandrechtsübergangs zu prüfen" refs]
  | .statutory f =>
    if f.ref != s.ref then gap "Gesetzlicher Übergang gerade des bezeichneten Forderungsumfangs zwischen den beiden Gläubigern" refs
    else .all [.check "Der konkrete gesetzliche Rechtsgrund ist eigenständig bezeichnet" !f.legalGround.isEmpty,
      f.acquiredAt.seen s.asOf "Die gesetzliche Forderungsnachfolge ist bereits eingetreten" refs,
      order f.acquiredAt s.when same "Gesetzlicher Forderungsübergang und Pfandrechtsposition werden zum selben Zeitpunkt beurteilt" refs,
      fact "Aus dem bezeichneten gesetzlichen Tatbestand ist der Übergang der konkreten Forderung hergeleitet"
        f.claimTransitionsByThisLegalGround refs]
  | .unknown => gap "Wirksamer Rechtsgrund und Zeitpunkt der Forderungsübertragung" refs
  | .disputed => fact "Wirksamer Übergang der konkreten Forderung ist streitig" .disputed refs

private def Succession.excludesPledge (s : Succession) : Guard :=
  let refs := [waiverSource]
  match s.pledgeExclusion with
  | .noneProved e => .deny (fact "Ausschluss des Pfandrechtsübergangs ist bei genau dieser Übertragung rechtlich verneint"
      (if e == .no then .unknown else e) refs)
  | .reviewed e =>
    if e.ref != s.ref || e.security != s.key.id then gap "Übergangsausschluss für dieses Pfandrecht und genau diese Forderungsübertragung" refs
    else
      match tick s.when with
      | some t =>
        if e.operativeAt == t then fact "Der Übergang dieses Pfandrechts ist bei der konkreten Forderungsübertragung wirksam ausgeschlossen"
          e.agreedToExcludeWithThisTransfer refs
        else gap "Ausschluss bei der tatsächlich wirksamen Übertragung des bezeichneten Forderungsumfangs" refs
      | none => gap "Rechtlich maßgeblicher Zeitpunkt des Übergangsausschlusses" refs
  | .unknown => gap "Ob gerade dieses Pfandrecht bei der konkreten Forderungsübertragung ausgeschlossen wurde" refs
  | .disputed => fact "Ausschluss des Übergangs genau dieses Pfandrechts ist streitig" .disputed refs

private def Succession.base (s : Succession) : Guard :=
  let refs := [pledgeFollowsSource, waiverSource]
  .all [s.samePartiesAndClaim refs, s.prior.secures s.activation refs, s.claimOperates]

private def Succession.carriesPledge (s : Succession) : Guard := .all [s.base, .deny s.excludesPledge]

def successionRules (s : Succession) : List (Branch String) :=
  let when := tick s.when
  let subject := s.key.id
  [branch "1250-pledge-follows-its-specific-transferred-claim" [pledgeFollowsSource, AssignmentConsequences.pledgeSource] subject
    s!"Das Pfandrecht geht in dem geprüften Forderungsumfang mit der Forderung auf {s.ref.acquirer} über."
    s.carriesPledge when,
   branch "1250-pledge-extinguished-if-excluded-on-claim-transfer" [waiverSource] subject
    "Das Pfandrecht erlischt im geprüften Umfang bei der Forderungsübertragung wegen des wirksamen gleichzeitigen Übergangsausschlusses."
    (.all [s.base, s.excludesPledge]) when]

structure SeparateLienConveyance where
  pledge : PledgeKey
  claim : String
  disposition : String
  transferor : String
  intendedAcquirer : String
  attemptedAt : Observation
  purportedLienTransferWithoutClaim : Evidence := .unknown
  noAccompanyingClaimTransferAtThisEvent : Evidence := .unknown
  deriving Repr

def isolatedLienRule (security : PledgeAt) (d : SeparateLienConveyance) : Branch String :=
  let refs := [aloneSource]
  let guard := Guard.all [security.guard refs,
    .check "Dingliche Übertragung betrifft das konkrete Pfandrecht und die bezeichnete Forderung"
      (d.pledge == security.key && d.claim == security.pledge.claim.id && !d.disposition.isEmpty &&
        d.transferor == security.holder && !d.intendedAcquirer.isEmpty && d.transferor != d.intendedAcquirer),
    order d.attemptedAt security.atTime same "Pfandrechtsposition und isolierter Übertragungsversuch sind zeitlich genau zugeordnet" refs,
    fact "Der bezeichnete Vorgang soll das Pfandrecht isoliert übertragen" d.purportedLienTransferWithoutClaim refs,
    fact "Ein gleichzeitiger Übergang der zugeordneten Forderung ist ausdrücklich ausgeschlossen"
      d.noAccompanyingClaimTransferAtThisEvent refs]
  branch "1250-isolated-pledge-transfer-cannot-operate" refs security.key.id
    "Der für diese Forderung bezeichnete Pfandrechtserwerb scheitert an der fehlenden Mitübertragung der Forderung."
    guard (tick d.attemptedAt)

structure DeliveryDemand where
  pledge : PledgeKey
  disposition : String
  newCreditor : String
  formerCreditor : String
  reviewedAt : Observation
  pledgeStillHeldByNewCreditorAtReview : Evidence := .unknown
  priorCreditorStillCapableOfDelivery : Evidence := .unknown
  dutyToHandOverInThisScopeStillUnfulfilled : Evidence := .unknown
  deriving Repr

def deliveryDemandRule (s : Succession) (d : DeliveryDemand) : Branch String :=
  let refs := [deliveryDemandSource, pledgeFollowsSource]
  let guard := Guard.all [s.carriesPledge,
    .check "Herausgabeverlangen betrifft das bezeichnete Pfand und die unmittelbar beteiligten Rechtsnachfolger"
      (d.pledge == s.key && d.disposition == s.ref.disposition && d.newCreditor == s.ref.acquirer && d.formerCreditor == s.ref.former),
    d.reviewedAt.seen s.asOf "Zeitpunkt des geprüften Herausgaberechts" refs,
    order s.when d.reviewedAt Moment.noLaterThan "Das Pfandrecht ist am Prüfzeitpunkt bereits übergegangen" refs,
    fact "Dem neuen Gläubiger steht das konkrete Pfandrecht bei Prüfung der Herausgabe weiterhin zu" d.pledgeStillHeldByNewCreditorAtReview refs,
    fact "Der ehemalige Pfandgläubiger kann die konkrete Sache in der rechtlich maßgeblichen Besitzkonstellation herausgeben"
      d.priorCreditorStillCapableOfDelivery refs,
    fact "Die Herausgabepflicht ist in diesem Umfang bei der Prüfung noch nicht erfüllt" d.dutyToHandOverInThisScopeStillUnfulfilled refs]
  branch "1251-new-pledgee-may-demand-the-thing-from-the-former" refs s.key.object.thing
    s!"{s.ref.acquirer} kann von {s.ref.former} die bezeichnete Pfandsache herausverlangen."
    guard (tick d.reviewedAt)

inductive PossessionMode where
  | receivedLater
  | alreadyPossessed (continuedUntilClaimTransfer : Evidence)
  | unknown | disputed
  deriving Repr

structure PossessionSuccession where
  pledge : PledgeKey
  disposition : String
  receiver : String
  actualPossession : Observation
  mode : PossessionMode
  sufficientPossessionOfThisThingInThisRole : Evidence := .unknown
  transferredPledgeStillHeldAtDutyChange : Evidence := .unknown
  deriving Repr

private def PossessionSuccession.dutyChange (d : PossessionSuccession) (s : Succession) : Observation :=
  match d.mode with
  | .receivedLater => d.actualPossession
  | .alreadyPossessed _ => s.when
  | .unknown => .unknown
  | .disputed => .disputed

private def PossessionSuccession.guard (d : PossessionSuccession) (s : Succession) : Guard :=
  let refs := [dutySuccessionSource]
  let orderedPossession := match d.mode with
    | .receivedLater => order s.when d.actualPossession Moment.noLaterThan "Rechtlich hinreichender Besitz wird beim oder nach dem Übergang des Pfandrechts erlangt" refs
    | .alreadyPossessed continued => .all [
      order d.actualPossession s.when Moment.noLaterThan "Rechtlich hinreichender Besitz ist schon bei der Forderungsübertragung vorhanden" refs,
      fact "Zuvor erlangter Besitz liegt beim wirksamen Übergang des Pfandrechts weiterhin vor" continued refs]
    | .unknown => gap "Wann der konkrete rechtlich hinreichende Besitz beim neuen Pfandgläubiger vorlag" refs
    | .disputed => fact "Besitzgeschichte beim nachfolgenden Pfandgläubiger ist streitig" .disputed refs
  if d.pledge != s.key || d.disposition != s.ref.disposition || d.receiver != s.ref.acquirer then
    gap "Besitzwechsel für dieselbe Sache an den konkreten neuen Pfandgläubiger" refs
  else .all [s.carriesPledge,
    d.actualPossession.seen s.asOf "Rechtlich hinreichender konkreter Besitz des neuen Pfandgläubigers ist erlangt" refs,
    orderedPossession,
    fact "Der konkret erworbene Besitz erfüllt für diese Sache die Besitzvoraussetzung des § 1251 Abs. 2"
      d.sufficientPossessionOfThisThingInThisRole refs,
    fact "Der Erwerber hält im Zeitpunkt des Eintritts in die Pflichten das von der Forderungsübertragung erfasste Pfandrecht"
      d.transferredPledgeStillHeldAtDutyChange refs]

def custodySuccessionRule (s : Succession) (possession : PossessionSuccession) : Branch String :=
  let refs := [dutySuccessionSource]
  let guard := Guard.all [possession.guard s,
    .check "Verpfänder als Begünstigter der Pflichten ist bezeichnet" !s.pledgor.isEmpty]
  branch "1251-new-pledgee-enters-duties-towards-pledgor-on-possession" refs s.key.id
    s!"Mit dem rechtlich hinreichenden Besitz tritt {s.ref.acquirer} anstelle von {s.ref.former} in die mit dem Pfandrecht verbundenen Pflichten gegenüber {s.pledgor} ein."
    guard (tick (possession.dutyChange s))

structure CustodyLoss where
  pledge : PledgeKey
  disposition : String
  duty : String
  obligee : String
  violatingCreditor : String
  breachedAt : Observation
  dutyIsConnectedWithThisPledge : Evidence := .unknown
  resultingCompensableLossOwedByNewCreditor : Evidence := .unknown
  amount : Option Money := none
  deriving Repr

private def Succession.exceptions (s : Succession) : Guard × Guard :=
  match s.transfer with
  | .statutory _ => (.top, .bottom)
  | .assignment _ obligation =>
    let refs := [mandatoryAssignmentSource]
    let checked := match obligation with
      | none => gap "Ob die konkrete Abtretung gesetzlich geschuldet war" refs
      | some proof =>
        if proof.ref != s.ref then gap "Aus gesetzlicher Pflicht erfolgte Abtretung gerade dieser Forderung" refs
        else
          let when := order proof.examinedAt s.when same "Gesetzliche Abtretungspflicht wird bei der konkret wirksamen Abtretung geprüft" refs
          if when.established false then gap "Gesetzliche Abtretungspflicht bei genau dieser Zeitmarke" refs
          else .all [when, fact "Die Forderung wurde dem neuen Gläubiger aufgrund einer gesetzlichen Verpflichtung abgetreten"
            proof.obligationFollowsFromStatuteForThisAssignment refs]
    (.bottom, checked)
  | .unknown => (gap "Gesetzlicher Übergang der Forderung" [successorByLawSource], gap "Gesetzliche Abtretungspflicht" [mandatoryAssignmentSource])
  | .disputed => (fact "Gesetzlicher Übergang oder Abtretung streitig" .disputed [successorByLawSource],
    fact "Gesetzliche Abtretungspflicht streitig" .disputed [mandatoryAssignmentSource])

def custodyLiabilityRules (s : Succession) (possession : PossessionSuccession) (d : CustodyLoss) : List (Branch String) :=
  let refs := [formerSuretySource, dutySuccessionSource, successorByLawSource, mandatoryAssignmentSource]
  let successorDuty := custodySuccessionRule s possession
  let damage := Guard.all [successorDuty.guard,
    .check "Verletzung betrifft genau den neuen Pfandgläubiger und eine konkrete Pflicht gegenüber dem Verpfänder"
      (d.pledge == s.key && d.disposition == s.ref.disposition && d.obligee == s.pledgor && !d.duty.isEmpty && d.violatingCreditor == s.ref.acquirer),
    d.breachedAt.seen s.asOf "Erfüllungsversäumnis des neuen Pfandgläubigers ist festgestellt" refs,
    order (possession.dutyChange s) d.breachedAt Moment.noLaterThan "Der Neuerwerber war bei Verletzung bereits Schuldner der mit dem Pfandrecht verbundenen Pflicht" refs,
    fact "Die verletzte Pflicht ist eine mit diesem Pfandrecht verbundene Verbindlichkeit gegenüber diesem Verpfänder" d.dutyIsConnectedWithThisPledge refs,
    fact "Aufgrund der Pflichtverletzung schuldet der neue Pfandgläubiger Ersatz des konkret verursachten Schadens"
      d.resultingCompensableLossOwedByNewCreditor refs]
  let (statutory, mandatory) := s.exceptions
  let noException := Guard.deny (.any [statutory, mandatory])
  let reported := match d.amount with
    | some money => s!" Der bezifferte Schaden beträgt {money.units} {money.currencyUnit}."
    | none => " Die Bezifferung ist offen."
  [branch "1251-new-pledgee-owes-compensation-for-post-succession-breach" [formerSuretySource, dutySuccessionSource] d.duty
    (s!"{s.ref.acquirer} schuldet dem Verpfänder Ersatz des nach der Pflichtenübernahme entstandenen, vom Fall festgestellten Schadens." ++ reported)
    damage (tick d.breachedAt),
   branch "1251-former-pledgee-liable-like-surety-without-prior-enforcement-defence" [formerSuretySource, successorByLawSource, mandatoryAssignmentSource] d.duty
    (s!"{s.ref.former} haftet für den vom neuen Pfandgläubiger zu ersetzenden Schaden wie ein Bürge mit Verzicht auf die Einrede der Vorausklage." ++ reported)
    (.all [damage, noException]) (tick d.breachedAt),
   branch "1251-no-former-pledgee-liability-from-sentence-two-on-statutory-transfer" [successorByLawSource] s.key.id
    "Die besondere Haftung des bisherigen Pfandgläubigers aus § 1251 Abs. 2 Satz 2 ist wegen des gesetzlichen Forderungsübergangs ausgeschlossen."
    (.all [s.carriesPledge, statutory]) (tick s.when),
   branch "1251-no-former-pledgee-liability-from-sentence-two-on-required-assignment" [mandatoryAssignmentSource] s.key.id
    "Die besondere Haftung des bisherigen Pfandgläubigers aus § 1251 Abs. 2 Satz 2 ist wegen der konkret gesetzlich geschuldeten Abtretung ausgeschlossen."
    (.all [s.carriesPledge, mandatory]) (tick s.when)]

private def moment (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2033 month day, second⟩
private def on (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Observation :=
  .occurred (moment month day second)
private def asTick (o : Observation) : Tick := (tick o).getD 0
private def horizon := moment 7 20
private def old := "Nora"
private def next := "Pascal"
private def debtor := "Kian"
private def pledgor := "Ada"
private def owner := "Stefan"
private def buyer := "Lea"
private def redeemer := "Yusuf"
private def auctioneer := "Dana"
private def claim := "Gesicherte Forderung F77"
private def obj : MovablesTitle.Object := ⟨⟨"Bewegliche Pfandsache P77", .movable⟩, none⟩
private def cash (n : Nat) : Money := ⟨n, "Cent"⟩

private def pledged : MovablePledges.PledgeCase := {
  context := ⟨"Pfand P77", obj, pledgor, old, horizon, .yes,
    [⟨obj.key, moment 1 2, .before, .ownership pledgor, .yes⟩,
     ⟨obj.key, moment 1 2, .before, .directPossession pledgor, .yes⟩,
     ⟨obj.key, moment 1 2, .atTime, .directPossession old, .yes⟩]⟩
  claim := ⟨claim, debtor, old, .yes, .present .yes⟩
  agreement := ⟨⟨obj.key, pledgor, old, on 1 1, .yes⟩, claim, .yes, .yes⟩
  route := .delivery ⟨⟨obj.key, pledgor, old, on 1 2, .yes⟩, .pledgor, .yes, .yes⟩ }

private def activation : MovablePledges.SecuredClaimActivation :=
  { pledge := pledged.context.id, claim, exactClaimStillSecuredInThisReview := .yes }
private def security (when : Observation) : PledgeAt := ⟨pledged, .byOwner, when, old, .yes⟩
private def selling := on 6 13 35000
private def receiving := on 6 14
private def proposal : ProposedSale := ⟨⟨security selling, activation, .originallyForMoney .yes,
    ⟨claim, claim, .part, cash 7500, on 6 10, .yes⟩⟩, "Verwertung V77", selling, pledgor, .yes, .yes, cash 7500, .yes⟩
private def auction : OrdinaryPledgeSaleCompletion.AuctionSession :=
  ⟨⟨proposal.key, proposal.plan, auctioneer, on 6 13 33000, .onsite "Raum R1" .yes .yes, .yes⟩,
    "Versteigerung T77", on 6 13 33000, on 6 13 37000, .yes⟩
private def sold : Sale := ⟨proposal, "Kauf K77", buyer, owner, cash 8500, .publicAuction auction, .yes, .yes⟩
private def price : OrdinaryPledgeSaleCompletion.CompletedSale :=
  ⟨proposal, sold.purchase, buyer, sold.price, .auction auction, selling, .yes, .no⟩
private def receipt : OrdinaryPledgeSaleCompletion.ActualReceipt :=
  ⟨proposal.key, sold.purchase, buyer, old, sold.price, receiving, .yes⟩
private def body : PledgeProtectionAndSubstitution.SaleProceeds :=
  ⟨sold.key, proposal.plan, "Fonds E7", cash 8500, receiving, .yes⟩
private def actualReceipt : ProceedsBasis := .received sold.purchase body
private def dualGround : CreditedPrice := ⟨price, ⟨sold.key, proposal.plan, .no, .yes⟩,
  ⟨sold.key, sold.purchase, .no, some receipt⟩, ⟨[], .yes⟩, []⟩
private def unreceivedPrice : CreditedPrice := { dualGround with payment := { dualGround.payment with actualReceipt := none } }
private def regularPrice : CreditedPrice := { dualGround with terms := { dualGround.terms with immediatePaymentRequired := .yes } }
private def allocation : AllocatedProceeds := ⟨sold.key, sold.purchase, old, claim, receiving, cash 8500, cash 7500, cash 5500, .yes, .yes⟩
private def asset : ReplacementAsset := ⟨sold.key, sold.purchase, "Überschuss-Konto U7", cash 3000, receiving, .receivedMoney, .yes⟩
private def publiclyAnnounced : OrdinaryPledgeSaleProcedure.PublicDisclosure := ⟨sold.key, {
  sale := ⟨⟨claim, "Geld", "Pfandgesicherter Betrag", debtor, old⟩, obj.thing.id, proposal.plan, auctioneer, asTick auction.opened⟩
  published := ⟨"Bekanntmachung B77", asTick (on 6 4), .yes⟩
  publicForThisAuction := .yes
  generallyDesignatesThing := .yes
  time := .found (tick auction.opened)
  venue := .found (some "Raum R1")
  access := .found none }⟩
private def verifiedSale : RealizationBasis := .ordinary ⟨.onlyOne .yes, .given publiclyAnnounced, .outside .yes, none, .yes, none⟩ (.noneConfirmed .yes)
private def saleAppearance : OwnershipAppearance := ⟨sold.key, sold.purchase, pledgor, old, selling, .no, .no, .yes⟩

private def redemptionDay := on 5 12
private def earlyPerformance : PerformancePlaceAndTime.TimeFacts :=
  ⟨⟨⟨claim, "Geschuldete Geldleistung", "Gesicherte Forderung", debtor, old⟩, ⟨"Entstehung der Forderung", asTick (on 1 1), .yes⟩,
    (horizon.tick?).getD 0, .yes, .yes⟩, .fixed (asTick (on 5 20)) .yes, .yes⟩
private def threatened : Redemption := ⟨security redemptionDay, activation, proposal.plan, redeemer, "Nachrangiges Pfandrecht P78",
  .yes, .yes, .yes, .timeRules earlyPerformance .yes⟩
private def payment : RedemptionPayment := ⟨sold.key, proposal.plan, "Ablösung A77", claim, redeemer, old, redemptionDay,
  cash 4000, cash 7500, .yes, .yes, .performance .yes, .yes⟩
private def deposit := { payment with method := .deposit "Hinterlegungsstelle H" .yes .yes .yes }
private def setoff := { payment with method := .setoff "Gegenforderung R77" redeemer old .yes .yes (on 5 9) }

private def acquiredAt := on 6 1
private def custodyAt := on 6 3
private def breachAt := on 6 6
private def part : PartRef := ⟨⟨claim, "Bestimmtes Schuldverhältnis S77", debtor, old⟩, .whole⟩
private def claimFrame : ClaimReleaseAndAssignment.ClaimFrame := ⟨part, (horizon.tick?).getD 0, .yes, .yes⟩
private def agreement : ClaimReleaseAndAssignment.Agreement := ⟨"Abtretung A71", old, next, part,
  ⟨"Rechtlich wirksame Abtretungsvereinbarung", asTick acquiredAt, .yes⟩, .yes, .yes⟩
private def assigned : ClaimReleaseAndAssignment.Assignment :=
  ⟨claimFrame, agreement, ⟨part, old, asTick acquiredAt, .yes⟩,
    .existing ⟨"Forderung entstanden", asTick (on 1 1), .yes⟩ .yes, .none .yes,
    some ⟨part, next, old, asTick acquiredAt, .no⟩, .ruledOut .yes, ⟨none, .yes⟩, ⟨none, .yes⟩, .unknown,
    some ⟨part, agreement.id, asTick acquiredAt, .ordinaryProperty, .yes⟩⟩
private def assignmentProof : AssignmentConsequences.Facts := ⟨assigned, .ordinary .yes⟩
private def grounded := assignmentProof.ref
private def optionalTransfer : Succession := ⟨security acquiredAt, activation, grounded,
  .assignment assignmentProof (some ⟨grounded, acquiredAt, .no⟩), .noneProved .yes, .yes⟩
private def compulsoryTransfer : Succession := { optionalTransfer with transfer := .assignment assignmentProof (some ⟨grounded, acquiredAt, .yes⟩) }
private def transferUnderStatute : Succession := { optionalTransfer with
  transfer := .statutory ⟨grounded, "Rechtlich festgestellte gesetzliche Rechtsnachfolge", acquiredAt, .yes⟩ }
private def excludedTransfer : Succession := { optionalTransfer with
  pledgeExclusion := .reviewed ⟨grounded, optionalTransfer.key.id, asTick acquiredAt, .yes⟩ }
private def attempt : SeparateLienConveyance := ⟨optionalTransfer.key, claim, "Isolierte Verfügung X4", old, next, acquiredAt, .yes, .yes⟩
private def requestingDelivery : DeliveryDemand := ⟨optionalTransfer.key, grounded.disposition, next, old, on 6 2, .yes, .yes, .yes⟩
private def custody : PossessionSuccession := ⟨optionalTransfer.key, grounded.disposition, next, custodyAt, .receivedLater, .yes, .yes⟩
private def preexistingPossession : PossessionSuccession := { custody with
  actualPossession := on 5 28
  mode := .alreadyPossessed .yes }
private def loss : CustodyLoss := ⟨optionalTransfer.key, grounded.disposition, "Verwahrung der Pfandsache nach § 1215",
  pledgor, next, breachAt, .yes, .yes, some (cash 1200)⟩

private def get (xs : List (Branch String)) (id : String) : Option (Branch String) := xs.find? (·.id == id)
private def supported (xs : List (Branch String)) (id : String) : Bool := ((get xs id).map (·.supported)).getD false
private def refuted (xs : List (Branch String)) (id : String) : Bool := ((get xs id).map (·.guard.established false)).getD false
private def unresolved (xs : List (Branch String)) (id : String) : Bool :=
  ((get xs id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def event (xs : List (Branch String)) (id : String) : Option Tick := (get xs id).bind (·.eventAt)
private def asOwner := "1247-claim-discharge-attributed-to-the-owner-only-in-the-entitled-share"
private def replaced := "1247-specific-residual-asset-takes-the-pledges-place"
private def imposedOwnership := "1248-pledgor-treated-as-owner-for-this-pledgee-in-this-sale"
private def realOwnership := "1248-actual-title-is-an-independent-question"
private def redemptionRight := "1249-owner-of-threatened-right-may-satisfy-when-debtor-may-perform"
private def successorClaim := "1249-statutory-claim-transfer-only-in-satisfied-share"
private def creditorRest := "1249-residual-creditors-claim-protected-from-prejudice"
private def carries := "1250-pledge-follows-its-specific-transferred-claim"
private def closes := "1250-pledge-extinguished-if-excluded-on-claim-transfer"
private def newDamage := "1251-new-pledgee-owes-compensation-for-post-succession-breach"
private def oldDamage := "1251-former-pledgee-liable-like-surety-without-prior-enforcement-defence"

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

theorem proceedsCreditAndContinuedReplacementConcernDistinctParts :
    split 8500 5500 = ⟨5500, 3000⟩ ∧
    supported (proceedsRules sold verifiedSale actualReceipt allocation (some asset)) asOwner = true ∧
    supported (proceedsRules sold verifiedSale actualReceipt allocation (some asset)) replaced = true ∧
    refuted (proceedsRules sold verifiedSale actualReceipt { allocation with creditorEntitlementMax := cash 7600 } (some asset)) asOwner = true ∧
    unresolved (proceedsRules sold verifiedSale actualReceipt { allocation with identifiedOwnerBeforeDisposal := .unknown } (some asset)) asOwner = true ∧
    supported (proceedsRules sold verifiedSale actualReceipt { allocation with identifiedOwnerBeforeDisposal := .unknown } (some asset)) replaced = true := by decide

theorem unrelatedCreditorCannotCarryTheEntitledProceedsShare :
    supported (proceedsRules sold verifiedSale actualReceipt allocation (some asset)) asOwner = true ∧
    unresolved (proceedsRules sold verifiedSale actualReceipt
      { allocation with creditor := "Aussenstehende Person X" } (some asset)) asOwner = true ∧
    unresolved (proceedsRules sold verifiedSale actualReceipt
      { allocation with creditor := "Aussenstehende Person X" } (some asset)) replaced = true := by decide

theorem receiptFictionAndLaterActualReceiptAccountForOnlyOnePurchasePrice :
    supported (proceedsRules sold verifiedSale (.purchasePrice dualGround) allocation (some asset)) asOwner = true ∧
    supported (proceedsRules sold verifiedSale (.purchasePrice dualGround) allocation (some asset)) replaced = true ∧
    supported (proceedsRules sold verifiedSale (.purchasePrice unreceivedPrice) { allocation with assessedAt := selling }) asOwner = true ∧
    unresolved (proceedsRules sold verifiedSale (.purchasePrice unreceivedPrice) { allocation with assessedAt := selling }) replaced = true ∧
    refuted (proceedsRules sold verifiedSale actualReceipt { allocation with assessedAt := selling }) asOwner = true := by decide

theorem onlyActualKnowledgeBlocksTheSaleSpecificOwnershipDeeming :
    supported (ownershipAppearanceRules sold saleAppearance) imposedOwnership = true ∧
    refuted (ownershipAppearanceRules sold saleAppearance) realOwnership = true ∧
    refuted (ownershipAppearanceRules sold { saleAppearance with beneficiaryKnowsPledgorIsNotOwner := .yes }) imposedOwnership = true ∧
    unresolved (ownershipAppearanceRules sold { saleAppearance with beneficiaryKnowsPledgorIsNotOwner := .unknown }) imposedOwnership = true ∧
    refuted (ownershipAppearanceRules sold { saleAppearance with beneficiary := buyer }) imposedOwnership = true ∧
    unresolved (ownershipAppearanceRules sold { saleAppearance with
      materialOwnershipOfThePledgor := .yes
      beneficiaryKnowsPledgorIsNotOwner := .yes }) imposedOwnership = true := by decide

theorem redemptionNeedsAThreatenedRightAndDebtorsPermissionRatherThanMaturity :
    supported (redemptionRules threatened) redemptionRight = true ∧
    refuted (redemptionRules { threatened with rightWouldBeLostThroughThisRealization := .no }) redemptionRight = true ∧
    refuted (redemptionRules { threatened with debtorMayPerform := .exact claim debtor old redemptionDay .no }) redemptionRight = true ∧
    unresolved (redemptionRules { threatened with debtorMayPerform := .unknown }) redemptionRight = true ∧
    supported (redemptionRules threatened (some payment)) successorClaim = true ∧
    supported (redemptionRules threatened (some payment)) creditorRest = true ∧
    refuted (redemptionRules threatened (some { payment with paid := cash 7500 })) creditorRest = true := by decide

theorem redemptionByDepositAndSetoffBothRequireEffectiveSettlement :
    supported (redemptionRules threatened (some deposit)) "1249-effective-redemption-through-deposit" = true ∧
    refuted (redemptionRules threatened (some { deposit with method := .deposit "Hinterlegungsstelle H" .yes .yes .no })) successorClaim = true ∧
    supported (redemptionRules threatened (some setoff)) "1249-effective-redemption-through-setoff" = true ∧
    (event (redemptionRules threatened (some setoff)) "1249-setoff-has-separate-established-legal-start" == tick (on 5 9)) = true ∧
    (event (redemptionRules threatened (some setoff)) successorClaim == tick redemptionDay) = true ∧
    refuted (redemptionRules threatened (some { setoff with method := .setoff "Gegenforderung R77" debtor old .yes .yes (on 5 9) })) successorClaim = true := by decide

theorem pledgeTransferDependsOnEffectiveClaimTransferAndExactExclusion :
    supported (successionRules optionalTransfer) carries = true ∧
    refuted (successionRules excludedTransfer) carries = true ∧
    supported (successionRules excludedTransfer) closes = true ∧
    unresolved (successionRules { optionalTransfer with pledgeExclusion := .unknown }) carries = true ∧
    unresolved (successionRules { optionalTransfer with pledgeExclusion := .noneProved .no }) closes = true ∧
    unresolved (successionRules { optionalTransfer with pledgeExclusion := .reviewed ⟨grounded, "Anderes Pfand", asTick acquiredAt, .yes⟩ }) carries = true ∧
    (isolatedLienRule optionalTransfer.prior attempt).supported = true ∧
    (isolatedLienRule optionalTransfer.prior { attempt with noAccompanyingClaimTransferAtThisEvent := .unknown }).supported = false := by decide

theorem possessionTimingSeparatesSurrenderEntitlementAndSuccessionInDuties :
    (deliveryDemandRule optionalTransfer requestingDelivery).supported = true ∧
    (custodySuccessionRule optionalTransfer { custody with actualPossession := .unknown }).supported = false ∧
    (custodySuccessionRule optionalTransfer custody).supported = true ∧
    ((custodySuccessionRule optionalTransfer custody).eventAt == tick custodyAt) = true ∧
    ((custodySuccessionRule optionalTransfer preexistingPossession).eventAt == tick acquiredAt) = true ∧
    (deliveryDemandRule excludedTransfer requestingDelivery).supported = false ∧
    refuted (custodyLiabilityRules optionalTransfer custody { loss with breachedAt := on 6 2 }) oldDamage = true := by decide

theorem formerPledgeeLiabilityAndTheTwoStatutoryExceptionsAreIndependentOfNewLiability :
    supported (custodyLiabilityRules optionalTransfer custody loss) oldDamage = true ∧
    supported (custodyLiabilityRules optionalTransfer custody loss) newDamage = true ∧
    supported (custodyLiabilityRules compulsoryTransfer custody loss) newDamage = true ∧
    supported (custodyLiabilityRules transferUnderStatute custody loss) newDamage = true ∧
    refuted (custodyLiabilityRules compulsoryTransfer custody loss) oldDamage = true ∧
    refuted (custodyLiabilityRules transferUnderStatute custody loss) oldDamage = true ∧
    supported (custodyLiabilityRules compulsoryTransfer custody loss) "1251-no-former-pledgee-liability-from-sentence-two-on-required-assignment" = true ∧
    supported (custodyLiabilityRules transferUnderStatute custody loss) "1251-no-former-pledgee-liability-from-sentence-two-on-statutory-transfer" = true ∧
    unresolved (custodyLiabilityRules { optionalTransfer with transfer := .assignment assignmentProof } custody loss) oldDamage = true := by decide

private def scenario (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"PS-" ++ id, description, findings, horizon.tick?, [], issues⟩

private def proceedsCases : List PackageCase := [
  scenario "1247-RECEIVED-PROCEEDS-CREDIT-AND-RESIDUAL-ASSET" "Nach dem ordnungsgemäßen Verkauf erhält der Pfandgläubiger 8500 Cent. Ihm gebühren davon 5500 Cent. Der rechtlich identifizierte übrige Erlös beträgt 3000 Cent. Eigentümer bei Veräußerung war Stefan."
    (proceedsRules sold verifiedSale actualReceipt allocation (some asset)),
  scenario "1247-APPLICATION-AMOUNT-EXCEEDS-OUTSTANDING" "In die Abrechnung sind 7600 Cent als gebührender Betrag eingestellt, obwohl die konkret betroffene Forderung nur noch in Höhe von 7500 Cent offen ist."
    (proceedsRules sold verifiedSale actualReceipt { allocation with creditorEntitlementMax := cash 7600 }),
  scenario "1247-SUBSTITUTE-REMAINS-WITH-OWNER-IDENTITY-OPEN" "Abrechnungsbeträge und Ersatzgegenstand stehen fest. Der rechtlich maßgebliche Eigentümer ist noch offen."
    (proceedsRules sold verifiedSale actualReceipt { allocation with identifiedOwnerBeforeDisposal := .unknown } (some asset)),
  scenario "1247-FOREIGN-CREDITOR-CANNOT-SUPPORT-ACCOUNTING" "Erlös und nominelle Abrechnungsbeträge sind belegt. Als Empfänger des Befriedigungsanteils ist eine Person angegeben, deren Pfandgläubigerstellung für diese Veräußerung und spätere Rechtsnachfolge offen sind."
    (proceedsRules sold verifiedSale actualReceipt { allocation with creditor := "Aussenstehende Person X" } (some asset)),
  scenario "1247-BOTH-RECEIPT-BASES-ONE-PRICE" "Der Kaufpreis gilt schon aufgrund der fehlenden Sofortzahlungsbestimmung als empfangen und geht später tatsächlich ein. Die beiden Gründe betreffen denselben Kaufpreis von 8500 Cent."
    (proceedsRules sold verifiedSale (.purchasePrice dualGround) allocation (some asset)),
  scenario "1247-RECEIPT-FICTION-WITHOUT-PROVEN-CASH-ASSET" "Der Kaufpreis gilt als empfangen. Der rechtlich gebührende Teil ist festgestellt. Ein konkreter Ersatzgegenstand des verbleibenden Erlöses ist noch nicht belegt."
    (proceedsRules sold verifiedSale (.purchasePrice unreceivedPrice) { allocation with assessedAt := selling }),
  scenario "1247-ACCOUNTING-BEFORE-OBSERVED-RECEIPT" "Die tatsächliche Gutschrift liegt nach der betrachteten Abrechnung. Sie ist der einzige Zahlungsbeleg in dieser Akte."
    (proceedsRules sold verifiedSale actualReceipt { allocation with assessedAt := selling }),
  scenario "1248-OWNERSHIP-DEEMED-WITH-NEGLIGENT-IGNORANCE" "Verpfänderin Ada war bei diesem Pfandverkauf nicht mehr Eigentümerin. Nora verkannte dies grob fahrlässig. Positive Kenntnis ist ausdrücklich ausgeschlossen."
    (ownershipAppearanceRules sold saleAppearance),
  scenario "1248-ACTUAL-KNOWLEDGE-BLOCKS-OWNERSHIP-DEEMING" "Nora wusste beim Verkauf, dass das Eigentum der Verpfänderin bereits beendet war."
    (ownershipAppearanceRules sold { saleAppearance with beneficiaryKnowsPledgorIsNotOwner := .yes }),
  scenario "1248-GROSS-NEGLIGENCE-DOES-NOT-SETTLE-KNOWLEDGE" "Grobe Fahrlässigkeit ist behauptet und belegt. Die Akte lässt den positiven Kenntnisstand bei dem Verkauf offen."
    (ownershipAppearanceRules sold { saleAppearance with beneficiaryKnowsPledgorIsNotOwner := .unknown }),
  scenario "1248-PURCHASER-CANNOT-INVOKE-PLEDGEES-DEEMING" "Die Käuferin möchte die auf den Pfandgläubiger bezogene Eigentümerbehandlung zugunsten der eigenen Rechtsstellung geltend machen."
    (ownershipAppearanceRules sold { saleAppearance with beneficiary := buyer })]

private def redemptionCases : List PackageCase := [
  scenario "1249-BEFORE-DUE-BUT-EARLY-PERFORMANCE-PERMITTED" "Ein nachrangiger Pfandgläubiger verlöre sein Recht durch die bevorstehende Veräußerung. Die Forderung wird erst am 20. Mai fällig, doch der Schuldner darf aufgrund der rechtlich einschlägigen Zweifelsregel am 12. Mai bereits leisten."
    (redemptionRules threatened),
  scenario "1249-NO-RIGHT-AT-RISK" "Das konkret bezeichnete Recht des Ablösenden ginge durch die bevorstehende Pfandveräußerung ausdrücklich nicht verloren."
    (redemptionRules { threatened with rightWouldBeLostThroughThisRealization := .no }),
  scenario "1249-NOT-YET-ALLOWED-TO-PERFORM" "Ein Recht an derselben Sache ist konkret gefährdet. Die Belege schließen die Leistungsbefugnis des Schuldners zum geprüften Zeitpunkt aus."
    (redemptionRules { threatened with debtorMayPerform := .exact claim debtor old redemptionDay .no }),
  scenario "1249-PAYMENT-PERMISSION-OPEN" "Die Gefährdung des Rechts steht fest, die zeitliche Leistungsbefugnis des Schuldners bleibt offen."
    (redemptionRules { threatened with debtorMayPerform := .unknown }),
  scenario "1249-PARTIAL-SATISFACTION-AND-CREDITOR-REST" "Yusuf löst die Verwertung durch eine im Fall rechtlich zulässige Teilbefriedigung in Höhe von 4000 der 7500 Cent ab. Der Rest muss vor nachteiliger Geltendmachung des Übergangs geschützt bleiben."
    (redemptionRules threatened (some payment)),
  scenario "1249-COMPLETE-SATISFACTION-WITHOUT-RESIDUAL" "Der Ablösende befriedigt den Gläubiger vollständig. Im geprüften Forderungsumfang verbleibt kein offener Rest."
    (redemptionRules threatened (some { payment with paid := cash 7500 })),
  scenario "1249-WITHDRAWAL-EXCLUDED-DEPOSIT" "Bei der einschlägigen öffentlichen Stelle ist die Teilzahlung für den Pfandgläubiger so hinterlegt, dass die konkrete Ablösung befreiend wirkt."
    (redemptionRules threatened (some deposit)),
  scenario "1249-DEPOSIT-WITHOUT-LIBERATING-EFFECT" "Die Hinterlegung hat stattgefunden, aber eine befreiende Wirkung für diese Forderung ist ausdrücklich ausgeschlossen."
    (redemptionRules threatened (some { deposit with method := .deposit "Hinterlegungsstelle H" .yes .yes .no })),
  scenario "1249-SETOFF-WITH-OWN-COUNTERCLAIM" "Der Ablösende rechnet bei der Ablösung am 12. Mai mit seiner eigenen Gegenforderung auf. Die Aufrechnungslage bestand bereits seit 9. Mai."
    (redemptionRules threatened (some setoff)),
  scenario "1249-COUNTERCLAIM-BELONGS-TO-ORIGINAL-DEBTOR" "Der Ablösende beruft sich auf eine Gegenforderung, die dem ursprünglichen Schuldner zusteht."
    (redemptionRules threatened (some { setoff with method := .setoff "Gegenforderung R77" debtor old .yes .yes (on 5 9) }))]

private def transferCases : List PackageCase := [
  scenario "1250-EFFECTIVE-ASSIGNMENT-CARRIES-PLEDGE" "Der vollständig geprüfte Forderungserwerb nach §§ 398–400 betrifft gerade die gesicherte Forderung. Ein Ausschluss des Pfandrechtsübergangs ist ausdrücklich verneint."
    (successionRules optionalTransfer),
  scenario "1250-PLEDGE-EXTINGUISHED-WITH-EXCLUSION" "Genau für die wirksame Abtretung ist der Ausschluss des Übergangs dieses Pfandrechts zum maßgeblichen Zeitpunkt belegt."
    (successionRules excludedTransfer),
  scenario "1250-FOREIGN-EXCLUSION-LEAVES-THIS-ISSUE-OPEN" "Die vorgelegte Regelung des Übergangsausschlusses betrifft ein anderes Pfandrecht. Der Ausschluss für das hier geprüfte Pfand bleibt offen."
    (successionRules { optionalTransfer with pledgeExclusion := .reviewed ⟨grounded, "Anderes Pfand", asTick acquiredAt, .yes⟩ }),
  scenario "1250-ISOLATED-TRANSFER-OF-PLEDGE" "Nur das Pfandrecht soll übergehen. Der gleichzeitige Übergang der gesicherten Forderung ist für den konkret bezeichneten Vorgang ausdrücklich ausgeschlossen."
    [isolatedLienRule optionalTransfer.prior attempt],
  scenario "1250-POSSIBLE-CLAIM-TRANSFER-UNKNOWN" "Der Aktenbestand lässt offen, ob zum konkret bezeichneten Pfandrechtsgeschäft die gesicherte Forderung mitübertragen wird."
    [isolatedLienRule optionalTransfer.prior { attempt with noAccompanyingClaimTransferAtThisEvent := .unknown }],
  scenario "1251-SURRENDER-CAN-BE-DEMANDED-BEFORE-POSSESSION" "Der neue Pfandgläubiger besitzt die Sache noch nicht. Der Altgläubiger kann sie herausgeben. Der Übergang aus der wirksamen Abtretung und das noch offene Herausgaberecht sind belegt."
    [deliveryDemandRule optionalTransfer requestingDelivery,
      custodySuccessionRule optionalTransfer { custody with actualPossession := .unknown }],
  scenario "1251-NO-DELIVERY-UNDER-EXTINGUISHED-LIEN" "Mit der Forderungsübertragung erlischt das Pfandrecht aufgrund wirksamen Ausschlusses. Es trägt keinen Herausgabeanspruch nach § 1251."
    [deliveryDemandRule excludedTransfer requestingDelivery],
  scenario "1251-LATER-POSSESSION-TRIGGERS-DUTIES" "Das Pfandrecht geht am 1. Juni über. Der Erwerber erhält Besitz an der Pfandsache am 3. Juni. Erst dann tritt er in die damit verbundenen Pflichten gegenüber der Verpfänderin ein."
    [custodySuccessionRule optionalTransfer custody],
  scenario "1251-EXISTING-POSSESSION-CONTINUES-THROUGH-TRANSFER" "Der spätere Pfandgläubiger besitzt die Sache schon am 28. Mai rechtlich hinreichend und weiterhin am Übergangstag. Der Pflichtwechsel wird beim Übergang am 1. Juni geprüft."
    [custodySuccessionRule optionalTransfer preexistingPossession],
  scenario "1251-ORDINARY-ASSIGNMENT-FORMER-PLEDGEE-ALSO-LIABLE" "Der neue Pfandgläubiger verletzt nach Besitzerwerb seine Verwahrungspflicht und schuldet der Verpfänderin Schadensersatz. Die freiwillige Abtretung beruht nicht auf einer gesetzlichen Pflicht."
    (custodyLiabilityRules optionalTransfer custody loss),
  scenario "1251-ALLEGED-BREACH-BEFORE-POSSESSION" "Der neue Pfandgläubiger soll eine pfandbezogene Pflicht bereits am 2. Juni verletzt haben. Seine Rolle als Besitzer und Nachfolger in den Pflichten entsteht erst am 3. Juni."
    (custodyLiabilityRules optionalTransfer custody { loss with breachedAt := on 6 2 }),
  scenario "1251-STATUTORY-CLAIM-TRANSFER-EXCLUDES-FORMER-LIABILITY" "Die Forderung geht aufgrund des festgestellten gesetzlichen Tatbestands über. Nach Besitzerwerb verursacht der neue Pfandgläubiger schuldhaft den festgestellten Schaden."
    (custodyLiabilityRules transferUnderStatute custody loss),
  scenario "1251-STATUTORILY-REQUIRED-ASSIGNMENT-EXCLUDES-FORMER-LIABILITY" "Eine gesetzliche Pflicht zur konkreten Abtretung steht fest. Schaden und Ersatzpflicht des neuen Pfandgläubigers nach Pflichtübergang sind eigenständig belegt."
    (custodyLiabilityRules compulsoryTransfer custody loss),
  scenario "1251-DUTY-TO-ASSIGN-UNKNOWN" "Die wirksame Abtretung und die spätere Ersatzpflicht des neuen Pfandgläubigers sind nachgewiesen. Ob die Abtretung gesetzlich geschuldet war, bleibt offen."
    (custodyLiabilityRules { optionalTransfer with transfer := .assignment assignmentProof } custody loss)]

def package : Package := ⟨"pledge-proceeds-and-succession", "Erlös, Ablösung und Wechsel des Pfandgläubigers nach §§ 1247–1251 BGB",
  proceedsCases ++ redemptionCases ++ transferCases⟩

end GermanLegalLean.BGB.PledgeProceedsAndSuccession
