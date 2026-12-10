import GermanLegalLean.Statutes.BGB.SpecialPledgeObjects

namespace GermanLegalLean.BGB.PledgedSecurities

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)
open PledgesOnRightsEstablishment (RightPledgeAt RightPledgeKey)
open PledgedClaimCollection (MaturityRecord)
open PledgeProtectionAndSubstitution (SaleAgentQualification)
open SpecialPledgeObjects (ObjectAt sameTime timeGuard tick)

abbrev collectionSource := "bgb.1294.1.pledgee-may-collect-securities-before-pledge-maturity"
abbrev terminationSource := "bgb.1294.1.pledgee-may-give-required-termination"
abbrev exclusiveRecipientSource := "bgb.1294.1.debtor-may-perform-only-to-pledgee"
abbrev freeHandSource := "bgb.1295.1.private-sale-of-order-paper-with-market-price-after-pledge-maturity"
abbrev commercialSource := "bgb.1295.2.corresponding-commercial-pledge-rules"
abbrev couponCoverageSource := "bgb.1296.1.security-pledge-covers-only-coupons-delivered-to-pledgee"
abbrev couponReturnSource := "bgb.1296.2.pledgor-may-demand-return-of-coupons-due-before-pledge-maturity"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard)
    (when : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then when else none⟩

structure PaperPledge where
  paper : ObjectAt
  position : RightPledgeAt
  deriving Repr

def PaperPledge.key (p : PaperPledge) : RightPledgeKey := p.paper.key

def PaperPledge.scope (p : PaperPledge) (refs : List String) : Guard := .all [
  p.paper.securityPaper refs, p.position.guard refs,
  matched (p.position.key == p.key) "Pfandposition und rechtlich klassifiziertes Wertpapier stimmen im geprüften Umfang überein" refs,
  timeGuard p.paper.atTime p.position.right.time sameTime
    "Bestand des Pfandrechts und Einordnung des Papiers betreffen denselben Bezugspunkt" refs]

structure PaperDebt where
  pledge : RightPledgeKey
  claim : String
  debtor : String
  checked : Observation
  isTheExactClaimEmbodiedInThisPaperAgainstThisDebtor : Evidence := .unknown
  requiresTermination : Evidence := .unknown
  deriving Repr

def PaperDebt.qualified (d : PaperDebt) (p : PaperPledge) (refs : List String) : Guard := .all [
  matched (d.pledge == p.key) "Verbriefte Forderung und Pfandposition betreffen dasselbe bezeichnete Papier" refs,
  .check "Verbriefte Forderung, ihre Schuldnerperson und die gesicherte Forderung sind getrennt bestimmt"
    (!d.claim.isEmpty && d.claim != p.key.claim && !d.debtor.isEmpty && d.debtor != p.position.holder),
  timeGuard d.checked p.paper.atTime sameTime "Die verbriefte Schuld und ihre Beteiligten sind beim Bezugspunkt festgestellt" refs,
  premise "Die bezeichnete Forderung ist im angegebenen Papier gegenüber genau diesem Schuldner verbrieft"
    d.isTheExactClaimEmbodiedInThisPaperAgainstThisDebtor refs]

def collectionAndTerminationRules (p : PaperPledge) (d : PaperDebt) : List (Branch String) :=
  let refs := [collectionSource, terminationSource, exclusiveRecipientSource]
  let covered := Guard.all [p.scope refs, p.paper.collectionPaper refs, d.qualified p refs]
  let event := tick p.paper.atTime
  [emit "1294-pledgee-has-collection-power-without-pledge-maturity" [collectionSource] d.claim
    s!"{p.position.holder} ist für die verbriefte Forderung zur Einziehung befugt. Pfandreife nach § 1228 Abs. 2 ist dafür entbehrlich."
    covered event,
   emit "1294-pledgee-may-give-termination-when-required" [terminationSource] d.claim
    s!"{p.position.holder} ist zur erforderlichen Kündigung der verbrieften Schuld berechtigt."
    (.all [covered, premise "Eine Kündigung gerade dieser verbrieften Schuld ist rechtlich erforderlich" d.requiresTermination refs]) event,
   emit "1294-debtor-may-perform-only-to-pledgee" [exclusiveRecipientSource] d.claim
    s!"{d.debtor} kann hinsichtlich der gesetzlichen Empfangszuständigkeit nur an {p.position.holder} leisten."
    covered event]

structure MarketReview where
  pledge : RightPledgeKey
  checked : Observation
  hasMarketPrice : CommercialPledgeEnforcement.MarketKind
  classificationOfPriceForThisPaper : Evidence := .unknown
  deriving Repr

def MarketReview.qualifies (m : MarketReview) (p : PaperPledge) (refs : List String) : Guard := .all [
  matched (m.pledge == p.key) "Marktpreisbeurteilung betrifft dasselbe verpfändete Papier" refs,
  timeGuard m.checked p.paper.atTime sameTime "Börsen- oder Marktpreis ist für denselben Stichtag bestimmt" refs,
  premise "Die Preisart ist für dieses Papier rechtlich zugeordnet" m.classificationOfPriceForThisPaper refs,
  match m.hasMarketPrice with
  | .exchange | .market => .top
  | .neither => .bottom
  | .unknown => gap "Börsen- oder Marktpreis dieses Papiers" refs
  | .disputed => premise "Börsen- oder Marktpreis des Papiers ist streitig" .disputed refs]

structure SalePlan where
  key : RightPledgeKey
  id : String
  atTime : Observation
  commissioningPledgee : String
  seller : String
  currentPrice : Money
  salePrice : Money
  sellerIsCommissionedForPreciselyThisSale : Evidence := .unknown
  priceIsCurrentForExactlyThisPaper : Evidence := .unknown
  qualification : SaleAgentQualification := .unknown
  deriving Repr

private def SalePlan.methods (s : SalePlan) (p : PaperPledge) : Guard :=
  let refs := [freeHandSource, PledgeProtectionAndSubstitution.freeHandSource]
  .all [matched (s.key == p.key && s.commissioningPledgee == p.position.holder)
      "Verkaufsauftrag ist genau diesem Pfandrecht und dem hierfür bestimmten Pfandgläubiger zugeordnet" refs,
    .check "Verkauf und beauftragte Verkaufsperson sind bestimmt" (!s.id.isEmpty && !s.seller.isEmpty),
    timeGuard s.atTime p.paper.atTime sameTime "Verkaufsweise und Marktpreis sind für den konkreten Verwertungszeitpunkt bestimmt" refs,
    premise "Die konkrete Verkaufsperson ist mit dem geprüften freihändigen Verkauf beauftragt" s.sellerIsCommissionedForPreciselyThisSale refs,
    premise "Der bezeichnete Kurs ist der laufende Börsen- oder Marktpreis gerade dieses Papiers" s.priceIsCurrentForExactlyThisPaper refs,
    .check "Der positive Verkaufspreis entspricht dem laufenden Kurs in derselben Einheit" (s.currentPrice.positive && s.salePrice == s.currentPrice),
    match s.qualification with
    | .broker authorized => premise "Handelsmakler ist öffentlich für Verkäufe dieser Art ermächtigt" authorized
        [PledgeProtectionAndSubstitution.brokerSource]
    | .auctioneer authorized => premise "Die Verkaufsperson ist zur öffentlichen Versteigerung befugt" authorized
        [PledgeProtectionAndSubstitution.auctioneerSaleSource]
    | .other => .bottom
    | .unknown => gap "Gesetzlich einschlägige Befugnis der Verkaufsperson" refs
    | .disputed => premise "Gesetzlich einschlägige Befugnis der Verkaufsperson ist streitig" .disputed refs]

private def PaperPledge.marketableOrder (p : PaperPledge) (m : MarketReview) (refs : List String) : Guard :=
  .all [p.scope refs, p.paper.orderPaper refs, m.qualifies p refs]

def freeHandSaleRules (p : PaperPledge) (m : MarketReview) (maturity : MaturityRecord)
    (plan : Option SalePlan := none) : List (Branch String) :=
  let source := [freeHandSource]
  let refs := [freeHandSource, PledgeProtectionAndSubstitution.freeHandSource,
    OrdinaryPledgeSaleAuthority.maturitySource, OrdinaryPledgeSaleAuthority.monetarySource]
  let base := Guard.all [p.marketableOrder m source, maturity.qualifies p.position]
  [emit "1295-pledgee-may-arrange-sale-under-section-1221" source p.key.subject
    "Nach Eintritt der Pfandreife darf der Pfandgläubiger das indossable Wertpapier zum Börsen- oder Marktpreis nach § 1221 verkaufen lassen."
    base (tick p.paper.atTime)] ++
  (plan.toList.map fun s =>
    emit "1295-identified-sale-plan-satisfies-the-section-1221-method" refs s.id
      "Der konkret beauftragte freihändige Verkauf erfüllt die geprüften Voraussetzungen zu Person und laufendem Preis."
      (.all [base, s.methods p]) (tick p.paper.atTime))

def commercialRegimeRule (p : PaperPledge) (m : MarketReview) : Branch String :=
  let refs := [commercialSource]
  emit "1295-commercial-pledge-rule-applies-correspondingly" refs p.key.subject
    "Für das verpfändete indossable Papier mit Börsen- oder Marktpreis gilt § 1259 entsprechend."
    (p.marketableOrder m refs) (tick p.paper.atTime)

/-- Die konkrete Übertragung der für § 1259 ausgewerteten Tatsachen auf ein
    Orderpapier verlangt einen zugeordneten Rechtsbefund zum Einzelfall. -/
def adaptedCommercialAgreementRules (p : PaperPledge) (m : MarketReview)
    (g : CommercialPledgeEnforcement.Case) (exactLegalAdaptation : Evidence) : List (Branch String) :=
  let refs := [commercialSource]
  let shared := Guard.all [p.marketableOrder m refs,
    matched (g.security.key.id == p.key.id && g.security.pledge.context.object.thing.id == p.key.right &&
      g.claim == p.key.claim && g.security.holder == p.position.holder)
      "Gewerbliche Abrede ist demselben Papier, Pfandgläubiger und derselben Sicherungsforderung zugeordnet" refs,
    timeGuard g.security.atTime p.paper.atTime sameTime "Abrede und Papierpfand werden zum selben Bezugspunkt geprüft" refs,
    timeGuard g.security.pledge.completed p.position.created sameTime "Die gewerbliche Abrede gehört zur festgestellten Bestellung dieses Papierpfands" refs,
    premise "Die konkreten rechtlichen Rollen und Umstände dieser Abrede sind für § 1259 entsprechend zugeordnet"
      exactLegalAdaptation refs]
  (CommercialPledgeEnforcement.agreementFindings g).map fun finding =>
    emit ("1295-" ++ finding.id) (commercialSource :: finding.sources) p.key.subject finding.outcome
      (.all [shared,finding.guard]) finding.eventAt

inductive CouponKind where
  | interest | annuity | profitShare | other | unknown | disputed
  deriving Repr

structure Coupon where
  pledge : RightPledgeKey
  id : String
  kind : CouponKind
  legallyBelongsToTheIdentifiedPaper : Evidence := .unknown
  deriving Repr

def Coupon.qualifies (c : Coupon) (p : PaperPledge) (refs : List String) : Guard := .all [
  p.scope refs,
  matched (c.pledge == p.key) "Schein und Wertpapierpfand stimmen im geprüften Umfang überein" refs,
  .check "Konkreter Schein ist bezeichnet" (!c.id.isEmpty && c.id != p.key.right),
  premise "Der Schein gehört rechtlich zum konkret verpfändeten Wertpapier" c.legallyBelongsToTheIdentifiedPaper refs,
  match c.kind with
  | .interest | .annuity | .profitShare => .top
  | .other => .bottom
  | .unknown => gap "Art des zum Papier gehörenden Scheins ist bestimmt" refs
  | .disputed => premise "Art des zum Papier gehörenden Scheins ist streitig" .disputed refs]

structure CouponDelivery where
  pledge : RightPledgeKey
  coupon : String
  recipient : String
  handedOver : Observation
  checkedAt : Observation
  legallyDeliveredToThePledgeeForThisPaper : Evidence := .unknown
  deriving Repr

def CouponDelivery.qualifies (d : CouponDelivery) (c : Coupon) (p : PaperPledge) (refs : List String) : Guard := .all [
  matched (d.pledge == p.key && d.coupon == c.id) "Übergabe betrifft denselben konkret bezeichneten Schein und dasselbe Papierpfand" refs,
  .check "Empfänger des konkreten Scheins ist der zugeordnete Pfandgläubiger" (d.recipient == p.position.holder),
  timeGuard d.checkedAt p.paper.atTime sameTime "Übergabeakte ist für den konkreten Prüfzeitpunkt erstellt" refs,
  timeGuard d.handedOver p.paper.atTime Moment.noLaterThan "Der Schein wurde spätestens zum Prüfzeitpunkt übergeben" refs,
  premise "Die Übergabe des Scheins an den Pfandgläubiger für dieses Wertpapierpfand ist rechtlich vollzogen"
    d.legallyDeliveredToThePledgeeForThisPaper refs]

def couponCoverageRule (p : PaperPledge) (c : Coupon) (d : CouponDelivery) : Branch String :=
  let refs := [couponCoverageSource]
  let acquired := do
    let paperPledge ← p.position.created.when?
    let couponDelivered ← d.handedOver.when?
    (if paperPledge.noLaterThan couponDelivered then couponDelivered else paperPledge).tick?
  emit "1296-delivered-coupon-is-included-in-the-security-pledge" refs c.id
    "Mit der Übergabe und dem Bestehen des Wertpapierpfands wird der zugehörige Schein von dessen Haftung erfasst."
    (.all [c.qualifies p refs, d.qualifies c p refs]) acquired

structure ImmaturityHistory where
  pledge : RightPledgeKey
  through : Observation
  fullSection1228RequirementsHadNeverBeenMet : Evidence := .unknown
  deriving Repr

inductive FirstReadiness where
  | established (readiness : MaturityRecord) (earliestForThisSecuredClaim : Evidence)
  | notYet (history : ImmaturityHistory)
  | unknown | disputed
  deriving Repr

private def verifiedFirstReadiness (p : PaperPledge) (m : MaturityRecord) (first : Evidence)
    (refs : List String) : Guard := .all [
  m.qualifies {p.position with right.time := m.atTime},
  timeGuard m.atTime p.paper.atTime Moment.noLaterThan
    "Der belegte erste Eintritt der Pfandreife liegt spätestens zum Prüfzeitpunkt vor" refs,
  premise "Genau dieser Zeitpunkt ist der erste Eintritt aller Voraussetzungen des § 1228 Absatz 2 für die gesicherte Forderung" first refs]

def FirstReadiness.afterCouponDue (r : FirstReadiness) (p : PaperPledge) (due : Observation) : Guard :=
  let refs := [couponReturnSource,OrdinaryPledgeSaleAuthority.maturitySource,OrdinaryPledgeSaleAuthority.monetarySource]
  match r with
  | .established m first => .all [
      verifiedFirstReadiness p m first refs,
      timeGuard due m.atTime (fun a b => !(b.noLaterThan a))
        "Die Fälligkeit des Scheins muss strikt vor dem ersten Eintritt der Pfandreife liegen" refs]
  | .notYet h => .all [
      matched (h.pledge == p.key) "Verlauf ohne Pfandreife wird für diese gesicherte Forderung geprüft" refs,
      timeGuard h.through p.paper.atTime Moment.noLaterThan "Der belegte Verlauf reicht höchstens bis zum Prüfzeitpunkt" refs,
      timeGuard due h.through Moment.noLaterThan "Die Prüfung des Verlaufs ohne Pfandreife umfasst die Fälligkeit des Scheins" refs,
      premise "Bis zu diesem Zeitpunkt sind die Voraussetzungen des § 1228 Absatz 2 nach vollständig geprüftem Verlauf zu keiner Zeit eingetreten"
        h.fullSection1228RequirementsHadNeverBeenMet refs]
  | .unknown => gap "Erster Eintritt der Pfandreife oder durchgehendes Ausbleiben bis zur Fälligkeit des Scheins" refs
  | .disputed => premise "Rechtlicher Verlauf der Pfandreife ist streitig" .disputed refs

structure CouponDemand where
  pledge : RightPledgeKey
  coupon : String
  requestedBy : String
  checked : Observation
  fallsDue : Observation
  thisPersonIsThePledgorForTheSpecifiedPledge : Evidence := .unknown
  exactCouponMaturityLegallyDetermined : Evidence := .unknown
  couponStillHeldForThisPledge : Evidence := .unknown
  contraryTermsApply : Evidence := .unknown
  deriving Repr

private def CouponDemand.temporalAvailability (q : CouponDemand) (p : PaperPledge)
    (r : FirstReadiness) (refs : List String) : Guard :=
  let undecided := gap "Ob die Herausgabe bereits vor Fälligkeit dieses Scheins verlangt werden kann, bleibt offen" refs
  match q.fallsDue, q.checked with
  | .occurred due, .occurred checked =>
    if due.noLaterThan checked then r.afterCouponDue p q.fallsDue
    else match r with
      | .established m first =>
        if (verifiedFirstReadiness p m first refs).established then r.afterCouponDue p q.fallsDue
        else undecided
      | _ => undecided
  | .disputed, _ | _, .disputed => premise "Zeitliche Voraussetzungen der Herausgabe sind streitig" .disputed refs
  | _, _ => gap "Fälligkeit dieses Scheins und Zeitpunkt der Herausgabeprüfung sind festgestellt" refs

def couponReturnRule (p : PaperPledge) (c : Coupon) (d : CouponDelivery)
    (request : CouponDemand) (r : FirstReadiness) : Branch String :=
  let refs := [couponReturnSource,couponCoverageSource]
  let guard := Guard.all [c.qualifies p refs,d.qualifies c p refs,
    matched (request.pledge == p.key && request.coupon == c.id)
      "Herausgabebefund betrifft genau den übergebenen Schein und dieselbe Pfandposition" refs,
    .check "Die als Verpfänder bezeichnete Person ist bestimmt" (!request.requestedBy.isEmpty && request.requestedBy != p.position.holder),
    timeGuard request.checked p.paper.atTime sameTime "Herausgabebefugnis und Rechtsbestand sind beim selben Bezugspunkt geprüft" refs,
    premise "Die bezeichnete Person ist im konkreten Umfang rechtlich Verpfänder" request.thisPersonIsThePledgorForTheSpecifiedPledge refs,
    premise "Der übergebene Schein ist hierfür weiterhin beim Pfandgläubiger" request.couponStillHeldForThisPledge refs,
    premise "Die Fälligkeit genau dieses Scheins ist rechtlich festgestellt" request.exactCouponMaturityLegallyDetermined refs,
    request.temporalAvailability p r refs,
    .deny (premise "Eine andere Bestimmung gilt für die Herausgabe gerade dieses Scheins" request.contraryTermsApply refs)]
  emit "1296-pledgor-may-demand-return-of-the-coupon-due-before-pledge-maturity" [couponReturnSource] c.id
    s!"{request.requestedBy} kann die Herausgabe dieses vor Eintritt der Pfandreife fälligen Scheins verlangen."
    guard (tick request.checked)

namespace Examples

open PledgeEnding.Examples (date atDate)

private def pledged (p : ObjectAt) : PaperPledge :=
  ⟨p,⟨⟨p.key,p.atTime,p.asOf,.otherRight,.yes,.yes⟩,"Pfandgläubigerin Bina",atDate 4 12,.yes⟩⟩

private def swap := pledged SpecialPledgeObjects.Examples.swap
private def order := pledged SpecialPledgeObjects.Examples.otherOrder
private def bearer := pledged SpecialPledgeObjects.Examples.bearer

private def debt (p : PaperPledge) (requires : Evidence := .yes) : PaperDebt :=
  ⟨p.key,"Verbriefte Forderung in " ++ p.key.right,"Verbriefte Schuldnerin Tal",p.paper.atTime,.yes,requires⟩

private def market : MarketReview := ⟨swap.key,swap.paper.atTime,.exchange,.yes⟩
private def freeHand : SalePlan :=
  ⟨swap.key,"Verkaufsauftrag W60",swap.paper.atTime,swap.position.holder,"Handelsmakler Karel",
    ⟨51000,"Cent"⟩,⟨51000,"Cent"⟩,.yes,.yes,.broker .yes⟩
private def mature : MaturityRecord :=
  ⟨swap.key,swap.key.claim,swap.position.holder,swap.paper.atTime,atDate 6 10,.part,.yes,.original .yes⟩
private def immature := {mature with dueExtent := .notDue, dueSince := .absent, amountOrPerformanceInThisExtentIsDue := .no}

private def businessPledge : PaperPledge := {swap with
  position.created := atDate 1 2
  position.holder := PledgeEnding.Examples.creditor}

private def businessAgreement : CommercialPledgeEnforcement.Case :=
  let p := businessPledge
  let stock : MovablesTitle.Object := ⟨⟨p.key.right,.movable⟩,none⟩
  let s := PledgeEnding.Examples.assessPledge p.key.id stock p.paper.atTime
  let security := {s with pledge.claim.id := p.key.claim, pledge.agreement.claim := p.key.claim}
  let atGrant := security.pledge.completed
  let owner := security.pledge.context.pledgor
  let creditor := security.holder
  let agreement : CommercialPledgeEnforcement.Agreement :=
    ⟨security.key,p.key.claim,"Verwertungsabrede bei der Bestellung W60",owner,creditor,atGrant,.atPledge .yes,
      ⟨security.key,owner,atGrant,.entrepreneur,.yes,.yes⟩,⟨security.key,creditor,atGrant,.publicLegalPerson,.yes,.yes⟩,
      ⟨security.key,atGrant,.exchange,.yes⟩,.privateSale .yes,.yes⟩
  ⟨security,agreement⟩

private def coupon (kind : CouponKind := .interest) : Coupon := ⟨bearer.key,"Schein Z70",kind,.yes⟩
private def delivery : CouponDelivery :=
  ⟨bearer.key,(coupon .interest).id,bearer.position.holder,atDate 4 15,bearer.paper.atTime,.yes⟩
private def demand (due : Observation := atDate 6 8) : CouponDemand :=
  ⟨bearer.key,(coupon .interest).id,"Verpfänderin Ria",bearer.paper.atTime,due,.yes,.yes,.yes,.no⟩
private def firstMaturity : FirstReadiness :=
  .established {mature with key := bearer.key, atTime := atDate 6 10} .yes
private def stillImmature : FirstReadiness := .notYet ⟨bearer.key,bearer.paper.atTime,.yes⟩

private def status (r : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  r.any fun b => b.id == id && b.guard.established polarity

set_option maxHeartbeats 9500000
set_option maxRecDepth 16000

theorem securities_create_collection_and_exclusive_receipt_before_ordinary_pledge_maturity :
    let asks := "1294-pledgee-may-give-termination-when-required"
    let collects := "1294-pledgee-has-collection-power-without-pledge-maturity"
    let recipient := "1294-debtor-may-perform-only-to-pledgee"
    (immature.qualifies swap.position).established false = true ∧
    status (collectionAndTerminationRules swap (debt swap)) collects = true ∧
    status (collectionAndTerminationRules swap (debt swap)) asks = true ∧
    status (collectionAndTerminationRules order (debt order .no)) asks false = true ∧
    status (collectionAndTerminationRules order (debt order .no)) recipient = true ∧
    status (collectionAndTerminationRules bearer (debt bearer)) collects = true ∧
    status (collectionAndTerminationRules swap (debt order)) collects = false := by decide

theorem sale_requires_maturity_order_transfer_market_price_and_the_authorized_method :
    let sale := "1295-pledgee-may-arrange-sale-under-section-1221"
    let method := "1295-identified-sale-plan-satisfies-the-section-1221-method"
    let high := {freeHand with salePrice.units := 52000}
    status (freeHandSaleRules swap market mature (some freeHand)) sale = true ∧
    status (freeHandSaleRules swap market mature (some freeHand)) method = true ∧
    status (freeHandSaleRules swap market mature (some high)) method false = true ∧
    status (freeHandSaleRules swap market mature (some {freeHand with qualification := .other})) method false = true ∧
    status (freeHandSaleRules swap market immature) sale false = true ∧
    status (freeHandSaleRules swap {market with hasMarketPrice := .neither} mature) sale false = true ∧
    (commercialRegimeRule swap market).supported = true ∧
    (commercialRegimeRule bearer {market with pledge := bearer.key}).guard.established false = true := by decide

theorem commercial_agreement_uses_the_corresponding_roles_and_needs_the_same_pledge_origin :
    let allows := "1295-1259-private-sale-agreement-permitted-at-current-price"
    let differentOrigin := {businessPledge with position.created := atDate 1 3}
    status (adaptedCommercialAgreementRules businessPledge market businessAgreement .yes) allows = true ∧
    status (adaptedCommercialAgreementRules businessPledge market businessAgreement .unknown) allows = false ∧
    status (adaptedCommercialAgreementRules differentOrigin market businessAgreement .yes) allows false = true := by decide

theorem coupon_coverage_binds_the_associated_coupon_and_its_actual_receipt_by_the_pledgee :
    (couponCoverageRule bearer (coupon .interest) delivery).eventAt.isSome = true ∧
    (couponCoverageRule bearer (coupon .annuity) delivery).supported = true ∧
    (couponCoverageRule bearer (coupon .profitShare) delivery).supported = true ∧
    (couponCoverageRule bearer (coupon .interest) {delivery with handedOver := .absent}).guard.established false = true ∧
    (couponCoverageRule bearer (coupon .interest) {delivery with recipient := "Dritte Tia"}).guard.established false = true ∧
    (couponCoverageRule bearer {coupon .interest with legallyBelongsToTheIdentifiedPaper := .unknown} delivery).supported = false := by decide

theorem coupon_return_requires_due_date_strictly_before_pledge_maturity_and_no_contrary_terms :
    let c := coupon .interest
    (couponReturnRule bearer c delivery (demand (atDate 6 8)) firstMaturity).supported = true ∧
    (couponReturnRule bearer c delivery (demand (atDate 6 10)) firstMaturity).guard.established false = true ∧
    (couponReturnRule bearer c delivery (demand (atDate 6 11)) firstMaturity).guard.established false = true ∧
    (couponReturnRule bearer c delivery (demand (atDate 6 8)) stillImmature).supported = true ∧
    (couponReturnRule bearer c delivery {demand (atDate 6 8) with contraryTermsApply := .yes} stillImmature).guard.established false = true ∧
    (couponReturnRule bearer c delivery (demand (atDate 6 8)) .unknown).supported = false := by decide

theorem requesting_a_coupon_before_its_due_date_leaves_the_timing_open :
    let future := demand (atDate 6 19)
    let c := coupon .interest
    let ruling := couponReturnRule bearer c delivery future stillImmature
    let contrary := couponReturnRule bearer c delivery {future with contraryTermsApply := .yes} stillImmature
    let matureBeforeCoupon := couponReturnRule bearer c delivery future firstMaturity
    let predicted : FirstReadiness := .established
      {mature with key := bearer.key, atTime := atDate 6 20, dueSince := atDate 6 20} .yes
    let futurePotential := couponReturnRule bearer c delivery future predicted
    ruling.supported = false ∧ ruling.guard.established false = false ∧
    matureBeforeCoupon.guard.established false = true ∧
    futurePotential.supported = false ∧ futurePotential.guard.established false = false ∧
    contrary.guard.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"PS-" ++ id,description,rows,swap.paper.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "BILL-COLLECTION-BEFORE-MATURITY" "Der Wechsel ist verpfändet, die Sicherungsforderung ist noch nicht fällig. Einziehung, erforderliche Kündigung und Empfangszuständigkeit betreffen die verbriefte Schuld."
    (collectionAndTerminationRules swap (debt swap)),
  demo "ORDER-PAPER-WITHOUT-TERMINATION-REQUIREMENT" "Der Orderscheck ist verpfändet. Die Einziehung erfordert nach dem Rechtsbefund keine Kündigung."
    (collectionAndTerminationRules order (debt order .no)),
  demo "BEARER-SECURITY-COLLECTION" "Die verbriefte Schuld aus einem Inhaberpapier ist der konkret geprüften Pfandposition zugeordnet."
    (collectionAndTerminationRules bearer (debt bearer)),
  demo "ARRANGED-MARKET-SALE-OF-MATURE-PLEDGE" "Der Pfandgläubiger beauftragt nach Eintritt der Pfandreife einen öffentlich ermächtigten Handelsmakler mit dem Verkauf zum laufenden Börsenpreis."
    (freeHandSaleRules swap market mature (some freeHand) ++ [commercialRegimeRule swap market]),
  demo "PRIVATE-SALE-WITHOUT-MATURITY" "Ein Marktpreis steht fest. Die Sicherungsforderung ist noch nicht fällig und die Voraussetzungen des § 1228 Abs. 2 fehlen."
    (freeHandSaleRules swap market immature),
  demo "SALE-OUTSIDE-CURRENT-MARKET-PRICE" "Der Verkaufsauftrag nennt bei nachgewiesener Pfandreife einen anderen Preis als den laufenden Börsenkurs."
    (freeHandSaleRules swap market mature (some {freeHand with salePrice.units := 52000})),
  demo "COMMERCIAL-RULE-DOES-NOT-FOLLOW-FOR-BEARER-PAPER" "Der Marktpreis gehört zu einem Inhaberpapier. Der Sonderverweis für indossable Papiere trägt hierfür nicht."
    [commercialRegimeRule bearer {market with pledge := bearer.key}],
  demo "MAPPED-COMMERCIAL-AGREEMENT" "Die Verwertungsabrede für den notierten Wechsel entspricht in ihrer geprüften rechtlichen Ausgestaltung der Abrede nach § 1259."
    (adaptedCommercialAgreementRules businessPledge market businessAgreement .yes),
  demo "COUPON-GIVEN-TO-PLEDGEE" "Der zum Wertpapier gehörende Zinsschein ist der bezeichneten Pfandgläubigerin übergeben."
    [couponCoverageRule bearer (coupon .interest) delivery],
  demo "COUPON-NOT-GIVEN-TO-PLEDGEE" "Der zum Wertpapier gehörende Schein wurde der Pfandgläubigerin nach dem festgestellten Verlauf nicht übergeben."
    [couponCoverageRule bearer (coupon .interest) {delivery with handedOver := .absent}],
  demo "COUPON-DUE-BEFORE-PLEDGE-MATURITY" "Der übergebene Schein wird zwei Tage vor dem ersten Eintritt der Pfandreife fällig. Eine abweichende Bestimmung ist ausgeschlossen."
    [couponReturnRule bearer (coupon .interest) delivery (demand (atDate 6 8)) firstMaturity],
  demo "COUPON-SIMULTANEOUS-WITH-PLEDGE-MATURITY" "Der Schein wird erst beim nachgewiesenen ersten Eintritt der Pfandreife fällig."
    [couponReturnRule bearer (coupon .interest) delivery (demand (atDate 6 10)) firstMaturity],
  demo "COUPON-REQUESTED-BEFORE-ITS-DUE-DATE" "Der Verpfänder verlangt Herausgabe eines bereits übergebenen Scheins vor dessen Fälligkeit. Der bisherige Verlauf ohne Pfandreife ist belegt."
    [couponReturnRule bearer (coupon .interest) delivery (demand (atDate 6 19)) stillImmature],
  demo "FUTURE-COUPON-AFTER-PROVED-PLEDGE-MATURITY" "Die Pfandreife ist bereits eingetreten. Der Schein wird erst zu einem späteren Zeitpunkt fällig."
    [couponReturnRule bearer (coupon .interest) delivery (demand (atDate 6 19)) firstMaturity],
  demo "COUPON-CONTRARY-TERMS" "Der Schein ist vor Pfandreife fällig, eine andere Bestimmung zur Herausgabe gilt."
    [couponReturnRule bearer (coupon .interest) delivery {demand (atDate 6 8) with contraryTermsApply := .yes} stillImmature]
]

end Examples

def package : Package :=
  ⟨"pledged-securities","Einziehung, Verkauf und Scheine bei Wertpapierpfand §§ 1294–1296 BGB",Examples.cases⟩

end GermanLegalLean.BGB.PledgedSecurities
