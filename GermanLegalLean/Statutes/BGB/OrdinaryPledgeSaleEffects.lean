import GermanLegalLean.Statutes.BGB.OrdinaryPledgeSaleCompletion

namespace GermanLegalLean.BGB.OrdinaryPledgeSaleEffects

open AvoidanceGrounds (Moment Observation)
open PledgeIncidentsAndCare (PledgeKey)
open MortgageEstablishmentAndScope (Money)
open OrdinaryPledgeSaleAuthority (SaleAuthority SelectionForSale)
open OrdinaryPledgeSaleProcedure (ProposedSale PublicDisclosure EnforcementTitle WarningProcedure)
open OrdinaryPledgeSaleCompletion (AuctionSession AuctionBidReview MetalValuation MetalFreeHandSale SaleTerms)

abbrev equivalentSource := "bgb.1242.1.1.lawful-realization-conveys-as-from-owner"
abbrev successfulPledgeeSource := "bgb.1242.1.2.same-acquisition-if-pledgee-wins"
abbrev extinguishedPledgeSource := "bgb.1242.2.1.pledges-extinguished-despite-buyers-knowledge"
abbrev extinguishedUsufructSource := "bgb.1242.2.2.usufruct-extinguished-as-a-rule"
abbrev superiorUsufructSource := "bgb.1242.2.2.usufruct-superior-to-every-pledge-survives"
abbrev maturityDefectSource := "bgb.1243.1.1.unlawful-sale-with-violation-of-1228-2"
abbrev numberDefectSource := "bgb.1243.1.1.unlawful-sale-with-violation-of-1230-sentence-2"
abbrev formDefectSource := "bgb.1243.1.1.unlawful-sale-with-violation-of-1235"
abbrev publicityDefectSource := "bgb.1243.1.1.unlawful-sale-with-violation-of-1237-sentence-1"
abbrev metalDefectSource := "bgb.1243.1.1.unlawful-sale-with-violation-of-1240"
abbrev damagesSource := "bgb.1243.2.1.damages-for-other-culpable-sale-violations"
abbrev missingPledgeSource := "bgb.1244.1.corresponding-good-faith-rules-when-no-pledge"
abbrev unlawfulSaleSource := "bgb.1244.1.corresponding-good-faith-rules-when-sale-unlawful"
abbrev titleFormSource := "bgb.1244.1.protected-enforcement-title-procedure"
abbrev statutoryFormSource := "bgb.1244.1.protected-sale-in-form-under-1235"
abbrev metalFormSource := "bgb.1244.1.protected-free-hand-sale-under-1240-2"
abbrev goodFaithTitleSource := "bgb.1244.1.corresponding-acquisition-rules-932-to-934"
abbrev goodFaithRightsSource := "bgb.1244.1.corresponding-effects-on-third-party-rights-936"
abbrev agreementSource := "bgb.1245.1.1.owner-and-pledgee-may-agree-on-different-method"
abbrev consentSource := "bgb.1245.1.2.third-person-must-consent-if-right-will-expire"
abbrev consentRecipientSource := "bgb.1245.1.3.third-person-consent-declared-to-beneficiary"
abbrev irrevocableSource := "bgb.1245.1.3.third-person-consent-irrevocable"
abbrev earlyWaiverSource := "bgb.1245.2.1.protected-requirements-cannot-be-waived-before-power-to-sell"
abbrev demandSource := "bgb.1246.1.1.any-participant-can-demand-equitable-other-sale-method"
abbrev courtSource := "bgb.1246.2.1.court-decides-in-absence-of-consensus"

private def p (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := p label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (x y : Moment) : Bool := x.noLaterThan y && y.noLaterThan x
private def order (a b : Observation) (rel : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match a, b with
  | .occurred x, .occurred y => .check label (rel x y)
  | .disputed, _ | _, .disputed => p label .disputed refs
  | .absent, _ | _, .absent => p label .no refs
  | _, _ => gap label refs

private def branch (id : String) (refs : List String) (subject result : String) (g : Guard)
    (when : Observation := .unknown) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, g, if g.established then tick when else none⟩
private def guardFor {α : Type} (xs : List (Branch α)) (id : String) (refs : List String) : Guard :=
  (xs.find? (·.id == id)).map (·.guard) |>.getD (gap s!"Anschlussprüfung {id} fehlt" refs)

structure EnforcementRun where
  title : EnforcementTitle
  tookPlaceUnderThisTitleAndEnforcementRules : Evidence := .unknown
  deriving Repr

structure MetalAfterAuction where
  earlierSale : ProposedSale
  auction : AuctionSession
  bids : AuctionBidReview
  earlierValue : MetalValuation
  saleValue : MetalValuation
  freer : MetalFreeHandSale
  deriving Repr

inductive Method where
  | publicAuction (session : AuctionSession)
  | market (sale : PledgeProtectionAndSubstitution.AtMarketPrice)
  | metal (sale : MetalAfterAuction)
  | enforcement (run : EnforcementRun)
  | other (description : String)
  | unknown | disputed
  deriving Repr

structure Sale where
  record : ProposedSale
  purchase : String
  buyer : String
  ownerBeforeSale : String
  price : Money
  method : Method
  soldAsPledgeInThisTransaction : Evidence := .unknown
  actualSaleOfThisThingToThisBuyer : Evidence := .unknown
  deriving Repr

def Sale.key (s : Sale) : PledgeKey := s.record.key
def Sale.seller (s : Sale) : String := s.record.authority.security.holder
def Sale.when (s : Sale) : Observation := s.record.saleAt
def Sale.asOf (s : Sale) : Moment := s.record.asOf

private def Sale.identity (s : Sale) : Guard := .all [
  s.record.authority.security.pledge.context.object.thing.identified,
  .check "Die Verwertung, der Kauf, die Sache, der als Pfandgläubiger Auftretende, der Erwerber und der Kaufpreis sind bezeichnet"
    (!s.key.id.isEmpty && !s.record.plan.isEmpty && !s.purchase.isEmpty && !s.seller.isEmpty && !s.buyer.isEmpty && s.price.positive)]

private def Sale.scope (s : Sale) (refs : List String) : Guard := .all [s.identity,
  s.when.seen s.asOf "Zeitpunkt des tatsächlich bezeichneten Pfandverkaufs" refs,
  p "Die Sache wurde als Pfand veräußert" s.soldAsPledgeInThisTransaction refs,
  p "Die tatsächliche Veräußerung ist demselben Vorgang, Gegenstand und Erwerber zugeordnet" s.actualSaleOfThisThingToThisBuyer refs]

private def Sale.pledgePosition (s : Sale) (refs : List String) : Guard := .all [
  order s.record.authority.security.atTime s.when same "Pfandrecht des Veräußerers ist beim konkreten Verwertungsvorgang geprüft" refs,
  s.record.authority.security.guard refs]

/-- Bei noch nicht beweisbarer wirksamer Bestellung bleibt offen, ob dem
    auftretenden Pfandverkäufer das Pfandrecht fehlt. -/
structure PledgeAssessment where
  pledge : PledgeKey
  seller : String
  statementAt : Observation
  sellerHasNoPledgeOnThisObject : Evidence := .unknown
  deriving Repr

private def PledgeAssessment.matchesSale (p : PledgeAssessment) (s : Sale) : Bool :=
  p.pledge == s.key && p.seller == s.seller

private def reconciledPledge (s : Sale) (proof : Option PledgeAssessment) (refs : List String) : Guard :=
  let guard := s.pledgePosition refs
  match proof with
  | none => guard
  | some proof =>
    let anchor := order proof.statementAt s.when same "Beide Pfandrechtsbelege betreffen denselben Veräußerungszeitpunkt" refs
    if proof.matchesSale s && anchor.established && guard.established &&
        (proof.sellerHasNoPledgeOnThisObject == .yes || proof.sellerHasNoPledgeOnThisObject == .disputed) then
      p "Ausdrücklich fehlendes und zugleich belegtes Pfandrecht am selben Gegenstand widersprechen einander" .disputed refs
    else guard

private def absentPledge (s : Sale) (proof : Option PledgeAssessment) : Guard :=
  let refs := [missingPledgeSource]
  match proof with
  | none => .all [.deny (s.pledgePosition refs), gap "Ausdrücklich geprüfter Ausschluss eines Pfandrechts des Veräußerers" refs]
  | some proof =>
    if !proof.matchesSale s then
      gap "Fehlendes Pfandrecht ist für dieselbe Sache und denselben Veräußerer zu klären" refs
    else
      let anchor := order proof.statementAt s.when same "Der Ausschluss ist zum Zeitpunkt dieses Pfandverkaufs geprüft" refs
      let lacks := p "Der konkrete Veräußerer hatte kein Pfandrecht an der verkauften Sache" proof.sellerHasNoPledgeOnThisObject refs
      if anchor.established && lacks.established && (s.pledgePosition refs).established then
        p "Ausdrücklich fehlendes und zugleich belegtes Pfandrecht am selben Gegenstand widersprechen einander" .disputed refs
      else if anchor.established false then gap "Pfandrechtslage zum Zeitpunkt genau dieser Veräußerung" refs
      else .all [anchor, lacks]

private def contextAt (c : ProposedSale) (when : Observation) : ProposedSale :=
  { c with saleAt := when, authority := { c.authority with security := { c.authority.security with atTime := when } } }

private def sameAuctionRecord (s : Sale) (a : AuctionSession) : Bool :=
  a.plan.pledge == s.key && a.plan.sale == s.record.plan

private def auctionIdentification (s : Sale) (a : AuctionSession) (refs : List String) : Guard := .all [
  .check "Tatsächlicher Termin gehört zu derselben Pfandsache und demselben Verwertungsverfahren"
    (sameAuctionRecord s a && !a.id.isEmpty && !a.plan.executor.isEmpty),
  a.opened.seen s.asOf "Tatsächlicher Beginn des Versteigerungstermins" refs,
  order a.plan.atTime a.opened same "Versteigerungs- und Terminakte bezeichnen denselben tatsächlichen Beginn" refs,
  order a.opened s.when Moment.noLaterThan "Der Zuschlag liegt beim oder nach Beginn des festgestellten Termins" refs,
  (match a.observedClosure s.record with
    | .occurred close => order s.when (.occurred close) Moment.noLaterThan "Der Zuschlag liegt vor oder beim belegten Terminende" refs
    | _ => .top),
  p "Genau diese Versteigerung wurde für die Pfandsache tatsächlich durchgeführt" a.heldInFactForThisPledgeSale refs]

private def publicForm (s : Sale) (a : AuctionSession) : Guard :=
  let refs := [statutoryFormSource, OrdinaryPledgeSaleProcedure.publicAuctionSource]
  let facts := Guard.all [auctionIdentification s a refs, p "Es handelt sich um eine öffentliche Versteigerung" a.plan.implementsLegallyPublicAuction refs,
    a.plan.mode.qualified]
  -- Eine Prüfung des korrekt ausgeführten öffentlichen Wegs ist auch bei fehlendem Pfandrecht möglich.
  if !sameAuctionRecord s a then gap "Tatsächliche Verkaufsform genau dieses Verwertungsvorgangs" refs
  else if (s.pledgePosition refs).established then
    .all [facts, guardFor (OrdinaryPledgeSaleProcedure.saleFormRules (contextAt s.record a.opened) (some a.plan))
      "1235-actual-method-qualifies-as-public-auction" refs]
  else facts

structure SaleMethodProof where
  pledge : PledgeKey
  sale : String
  purchase : String
  atTime : Observation
  requirementsOfThisParticularMethodMetIndependentlyOfExistenceOfLien : Evidence := .unknown
  deriving Repr

private def alternativeMethodProof (s : Sale) (proof : Option SaleMethodProof) (refs : List String) : Guard :=
  match proof with
  | none => gap "Die Anforderungen dieser tatsächlich durchgeführten Verkaufsweise sind unabhängig vom Pfandrecht zu prüfen" refs
  | some proof =>
    if proof.pledge != s.key || proof.sale != s.record.plan || proof.purchase != s.purchase then
      gap "Beleg für die Verkaufsweise dieses Kaufs" refs
    else .all [order proof.atTime s.when same "Die besonderen Anforderungen der Veräußerungsweise sind für den konkreten Verkauf geprüft" refs,
      p "Die für diesen tatsächlich ausgeführten Verfahrensweg geltenden Anforderungen sind unabhängig vom Pfandrecht geprüft"
        proof.requirementsOfThisParticularMethodMetIndependentlyOfExistenceOfLien refs]

private def marketForm (s : Sale) (m : PledgeProtectionAndSubstitution.AtMarketPrice)
    (additional : Option SaleMethodProof) : Guard :=
  let refs := [statutoryFormSource, OrdinaryPledgeSaleProcedure.freeHandSource]
  if m.pledge != s.key || m.sale != s.record.plan then gap "Laufender Preis und Verkaufsperson sind für diese Veräußerung zu prüfen" refs
  else .all [order m.atTime s.when same "Marktpreisbeleg gehört zum tatsächlich maßgeblichen Verkauf" refs,
    .check "Der festgestellte Kaufpreis ist der für diesen Weg geprüfte Marktpreis-Verkaufsbetrag" (m.proposedOrActualPrice == s.price),
    if (s.pledgePosition refs).established then
      guardFor (OrdinaryPledgeSaleProcedure.saleFormRules s.record none (some m)) "1235-market-price-allows-free-hand-method-under-1221" refs
    else alternativeMethodProof s additional refs]

private def metalForm (s : Sale) (m : MetalAfterAuction) (additional : Option SaleMethodProof) : Guard :=
  let refs := [metalFormSource, metalDefectSource, OrdinaryPledgeSaleCompletion.noSufficientBidSource]
  let proposed := m.freer.sale
  if proposed.key != s.key || proposed.plan != s.record.plan || m.earlierSale.key != s.key then
    gap "Akten des erfolglosen Termins und des Folgeverkaufs betreffen dieselbe Pfandsache" refs
  else .all [order proposed.saleAt s.when same "Prüfung des freihändigen Verkaufs gilt für den tatsächlichen Zeitpunkt" refs,
    .check "Der tatsächliche Kaufpreis entspricht genau dem geprüften freihändigen Preis" (m.freer.price == s.price),
    if (s.pledgePosition refs).established then
      guardFor (OrdinaryPledgeSaleCompletion.freeHandAfterAuctionRules m.earlierSale m.auction m.bids m.earlierValue m.saleValue m.freer)
        "1240-free-hand-sale-by-public-auction-authority-after-insufficient-bids" refs
    else alternativeMethodProof s additional refs]

private def enforcementForm (s : Sale) (f : EnforcementRun) : Guard :=
  let refs := [titleFormSource, OrdinaryPledgeSaleProcedure.titleSource]
  let title := f.title
  if title.pledge != s.key || title.sale != s.record.plan then gap "Vollstreckungstitel für diese Pfandsache und Verwertung" refs
  else .all [.check "Der Titel gegen den bezeichneten Eigentümer ist eindeutig zugeordnet"
      (!title.title.isEmpty && !s.ownerBeforeSale.isEmpty && title.againstOwner == s.ownerBeforeSale),
    order title.enforceableAt s.when Moment.noLaterThan "Vollstreckbarer Titel bestand bei dieser Veräußerung" refs,
    p "Der Titel betrifft genau dieses behauptete Verkaufsrecht" title.issuedForThisSaleRight refs,
    p "Der Titel war gegen den für die Verwertung maßgeblichen Eigentümer tatsächlich vollstreckbar"
      title.titleEnforceableAgainstLegallyRelevantOwner refs,
    p "Der konkrete Verkauf wurde nach den Vollstreckungsvorschriften aus genau diesem Titel bewirkt"
      f.tookPlaceUnderThisTitleAndEnforcementRules refs,
    if s.record.authority.guard.established then
      guardFor (OrdinaryPledgeSaleProcedure.procedureRouteRules s.record (some title))
        "1233-enforcement-procedure-available-with-title-against-owner" refs
    else .top]

private def methodUnknown (s : Sale) (refs : List String) : Guard :=
  match s.method with
  | .disputed => p "Tatsächliche Veräußerungsweise ist streitig" .disputed refs
  | _ => gap "Für diese Veräußerung gewählter Verfahrensweg" refs

private def protectedForms (s : Sale) (additional : Option SaleMethodProof) : Guard × Guard × Guard :=
  match s.method with
  | .publicAuction a => (.bottom, publicForm s a, .bottom)
  | .market m => (.bottom, marketForm s m additional, .bottom)
  | .metal m => (.bottom, .bottom, metalForm s m additional)
  | .enforcement e => (enforcementForm s e, .bottom, .bottom)
  | .other _ => (.bottom, .bottom, .bottom)
  | .unknown | .disputed =>
    (methodUnknown s [titleFormSource], methodUnknown s [statutoryFormSource], methodUnknown s [metalFormSource])

inductive PledgeNumber where
  | onlyOne (notPartOfLargerSelection : Evidence)
  | selected (exact : SelectionForSale)
  | unknown | disputed
  deriving Repr

inductive Publicity where
  | given (notice : PublicDisclosure)
  | omitted (noPublicAnnouncementForThisAuction : Evidence)
  | unknown | disputed
  deriving Repr

inductive MetalKindAtAward where
  | outside (notGoldOrSilver : Evidence)
  | valued (valuation : MetalValuation)
  | unknown | disputed
  deriving Repr

structure Review where
  number : PledgeNumber := .unknown
  publicity : Publicity := .unknown
  metalKind : MetalKindAtAward := .unknown
  specialMethod : Option SaleMethodProof := none
  independentLegalObstaclesExcluded : Evidence := .unknown
  sellerPledgeEvidence : Option PledgeAssessment := none
  deriving Repr

inductive Requirement where
  | warning | form | mode | publicity | personalNotice | terms | bidding | metal
  deriving BEq, DecidableEq, Repr

def Requirement.protected : Requirement → Bool
  | .form | .publicity | .metal => true
  | _ => false

structure Departure where
  sale : String
  id : String
  requirements : List Requirement
  consideredMethodActuallyUsed : Evidence := .unknown
  deriving Repr

private def Departure.named (d : Departure) (s : Sale) : Guard :=
  .check "Abweichende Verfahrensweise und betroffene Vorschriften sind für genau diesen Pfandverkauf bezeichnet"
    (d.sale == s.record.plan && !d.id.isEmpty && !d.requirements.isEmpty && d.requirements.eraseDups.length == d.requirements.length)

private def Departure.scope (d : Departure) (s : Sale) (refs : List String) : Guard := .all [d.named s,
  p "In der konkreten Veräußerung wurde die so bestimmte und keine andere abweichende Methode eingesetzt" d.consideredMethodActuallyUsed refs]

structure Consent where
  pledge : PledgeKey
  right : String
  departure : String
  holder : String
  recipient : String
  effectivelyReceived : Observation
  declarationForThisDeparture : Evidence := .unknown
  deriving Repr

structure AffectedRight where
  pledge : PledgeKey
  right : String
  holder : String
  beneficiary : String
  rightWouldExpireThroughThisSaleIfAuthorized : Evidence := .unknown
  beneficiaryLegallyDetermined : Evidence := .unknown
  consent : Option Consent := none
  deriving Repr

private def AffectedRight.needsConsent (r : AffectedRight) (s : Sale) : Guard :=
  let refs := [consentSource]
  .all [.check "Bezeichnetes Recht ist dasjenige eines Dritten an derselben Pfandsache"
      (r.pledge == s.key && !r.right.isEmpty && !r.holder.isEmpty && r.holder != s.seller && r.holder != s.ownerBeforeSale),
    p "Das bezeichnete Drittrecht würde durch die autorisierte Veräußerung erlöschen" r.rightWouldExpireThroughThisSaleIfAuthorized refs]

private def AffectedRight.received (r : AffectedRight) (s : Sale) (d : Departure) : Guard :=
  let refs := [consentSource, consentRecipientSource, irrevocableSource]
  match r.consent with
  | none => gap "Zustimmung des Drittrechtsinhabers zur konkret abweichenden Verwertung" refs
  | some c =>
    if c.pledge != s.key || c.right != r.right || c.departure != d.id || c.holder != r.holder then
      gap "Zustimmung genau dieses Berechtigten für dieses Recht und diese abweichende Verkaufsweise" refs
    else .all [.check "Adressat der Zustimmung ist der rechtlich bezeichnete Begünstigte" (!r.beneficiary.isEmpty && c.recipient == r.beneficiary),
      p "Erklärungsbegünstigter für diese Zustimmung ist individuell rechtlich festgestellt" r.beneficiaryLegallyDetermined refs,
      c.effectivelyReceived.seen s.asOf "Rechtlich wirksamer Zugang der Drittrechtszustimmung" refs,
      order c.effectivelyReceived s.when Moment.noLaterThan "Zustimmung liegt beim konkreten Verkaufsereignis vor" refs,
      p "Rechtsinhaber hat diese Zustimmung zum abweichenden Verfahren wirksam erklärt" c.declarationForThisDeparture refs]

private def completeness (e : Evidence) (label : String) (refs : List String) : Guard :=
  p label (match e with | .no => .unknown | _ => e) refs

structure Agreement where
  departure : Departure
  owner : String
  pledgee : String
  madeAt : Observation
  effectiveUnderstanding : Evidence := .unknown
  ownerAtUnderstanding : Evidence := .unknown
  pledgeeAtUnderstanding : Evidence := .unknown
  relevantRights : List AffectedRight := []
  rightReviewComplete : Evidence := .unknown
  authorityAtWaiver : Option SaleAuthority := none
  deriving Repr

private def Agreement.identity (a : Agreement) (s : Sale) : Guard :=
  let refs := [agreementSource]
  .all [a.departure.named s,
    .check "Vereinbarung betrifft die bezeichnete zuständige Eigentümerperson und den konkreten Pfandgläubiger"
      (!a.owner.isEmpty && a.owner == s.ownerBeforeSale && a.pledgee == s.seller && a.owner != a.pledgee),
    a.madeAt.seen s.asOf "Die abweichende Vereinbarung wurde tatsächlich getroffen" refs,
    order a.madeAt s.when Moment.noLaterThan "Die abweichende Verkaufsvereinbarung lag beim tatsächlichen Verkauf vor" refs,
    p "Teilnehmender war beim Vereinbarungsereignis die maßgebliche Eigentümerperson" a.ownerAtUnderstanding refs,
    p "Teilnehmender war bei Vereinbarung Pfandgläubiger für genau diese Sache" a.pledgeeAtUnderstanding refs,
    p "Die bezeichnete Einigung ist im Übrigen als Vereinbarung über diesen abweichenden Verfahrensweg wirksam" a.effectiveUnderstanding refs]

private def Agreement.protectedTiming (a : Agreement) (s : Sale) : Guard :=
  let refs := [earlyWaiverSource]
  if !a.departure.requirements.any Requirement.protected then .top
  else match a.authorityAtWaiver with
    | none => gap "Bei Verzicht auf die geschützte Vorschrift bestand die konkrete Verkaufsberechtigung bereits" refs
    | some f =>
      if f.security.key != s.key || f.claim != s.record.authority.claim || f.security.holder != s.seller then
        gap "Verkaufsberechtigung am Tag der Vereinbarung für diese Pfandsache, Forderung und diesen Gläubiger" refs
      else
        let when := order f.security.atTime a.madeAt same "Rechtliche Verwertungsbefugnis ist am Zeitpunkt des konkret vereinbarten Verzichts geprüft" refs
        if when.established then f.guard
        else if when.established false then gap "Verwertungsbefugnis ist zum tatsächlichen Verzichtszeitpunkt zu klären" refs
        else when

private def Agreement.rightPermissions (a : Agreement) (s : Sale) : Guard :=
  let refs := [consentSource]
  let records := a.relevantRights.filter (·.pledge == s.key)
  let permits (r : AffectedRight) : Guard :=
    if (records.filter (fun other => other.right == r.right && other.holder == r.holder)).length > 1 then
      p "Mehrfachakten zu demselben Recht und Inhaber sind vor Zustimmung und Reichweite abzugleichen" .disputed refs
    else .any [.deny (r.needsConsent s), r.received s a.departure]
  .all (completeness a.rightReviewComplete "Erfasst sind alle in Betracht kommenden, durch die abweichende Veräußerung erlöschenden Drittrechte" refs ::
    records.map permits)

private def Agreement.valid (a : Agreement) (s : Sale) : Guard :=
  .all [a.identity s, a.departure.scope s [agreementSource], a.protectedTiming s, a.rightPermissions s]

def agreementRules (s : Sale) (a : Agreement) : List (Branch String) :=
  let refs := [agreementSource, earlyWaiverSource, consentSource, consentRecipientSource, irrevocableSource]
  let base := s.identity
  [branch "1245-owner-and-pledgee-agreed-on-this-alternative" [agreementSource] s.purchase
    "Der maßgebliche Eigentümer und der Pfandgläubiger haben die konkret bezeichnete Verfahrensabweichung vereinbart."
    (.all [base, a.identity s]) a.madeAt,
   branch "1245-affected-rights-and-waiver-constraints-satisfied" refs s.purchase
    "Die abweichende Verkaufsweise ist aufgrund der Vereinbarung für die konkret bezeichneten Verfahrensanforderungen zulässig."
    (.all [base, a.valid s]) a.madeAt,
   branch "1245-protected-waiver-not-yet-available" [earlyWaiverSource] s.purchase
    "Der Verzicht auf die geschützte Vorschrift war mangels Verkaufsberechtigung im konkreten Zeitpunkt unzulässig."
    (.all [base, a.identity s, .check "Verzicht umfasst § 1235, § 1237 Satz 1 oder § 1240"
      (a.departure.requirements.any Requirement.protected), .deny (a.protectedTiming s)]) a.madeAt] ++
  a.relevantRights.flatMap fun r =>
    let needed := Guard.all [base, a.identity s, r.needsConsent s]
    let received := Guard.all [needed, r.received s a.departure]
    [branch "1245-consent-required-by-affected-third-party" [consentSource] r.right
      "Die Zustimmung des Inhabers dieses erlöschenden Drittrechts ist für die abweichende Verkaufsweise erforderlich."
      needed a.madeAt,
     branch "1245-third-party-consent-legally-addressed-and-irrevocable" [consentRecipientSource, irrevocableSource] r.right
      "Die erforderliche Zustimmung ist dem rechtlich Begünstigten gegenüber erklärt und nach § 1245 Abs. 1 Satz 3 unwiderruflich."
      received (r.consent.map (·.effectivelyReceived) |>.getD .unknown)]

structure Order where
  departure : String
  judgment : String
  effectiveAt : Observation
  establishesThisConcreteDifferentMethod : Evidence := .unknown
  determinesEffectOnPreciselyTheListedRequirements : Evidence := .unknown
  deriving Repr

structure EquitableMethod where
  departure : Departure
  participant : String
  requestedAt : Observation
  participatingInThisRealizationAtRequest : Evidence := .unknown
  equitableInInterestsOfParticipants : Evidence := .unknown
  noConsensusOnThisMethod : Evidence := .unknown
  courtOrder : Option Order := none
  deriving Repr

private def EquitableMethod.request (e : EquitableMethod) (s : Sale) : Guard :=
  let refs := [demandSource]
  .all [.check "Antrag betrifft dieselbe Verwertung und eine andere Art im Bereich §§ 1235 bis 1240"
      (e.departure.sale == s.record.plan && !e.departure.id.isEmpty && !e.participant.isEmpty &&
        !e.departure.requirements.isEmpty && !e.departure.requirements.contains .warning &&
        e.departure.requirements.eraseDups.length == e.departure.requirements.length),
    e.requestedAt.seen s.asOf "Die konkret abweichende Verkaufsweise ist verlangt" refs,
    order e.requestedAt s.when Moment.noLaterThan "Das Verlangen betrifft den bevorstehenden oder gleichzeitig vorbereiteten Verkauf" refs,
    p "Antragsteller ist an der konkreten Verwertung rechtlich beteiligt" e.participatingInThisRealizationAtRequest refs]

private def EquitableMethod.demand (e : EquitableMethod) (s : Sale) : Guard := .all [e.request s,
  p "Der genau beantragte abweichende Verfahrensweg entspricht nach billigem Ermessen den Interessen der Beteiligten"
    e.equitableInInterestsOfParticipants [demandSource]]

private def EquitableMethod.competent (e : EquitableMethod) (s : Sale) : Guard := .all [e.request s,
  p "Über die konkret verlangte Verfahrensabweichung kam keine Einigung zustande" e.noConsensusOnThisMethod [courtSource]]

private def EquitableMethod.authorized (e : EquitableMethod) (s : Sale) : Guard :=
  let refs := [courtSource]
  match e.courtOrder with
  | none => gap "Gerichtliche Entscheidung über genau die abweichende Verfahrensweise" refs
  | some j => .all [e.competent s, e.departure.scope s refs,
    .check "Entscheidung betrifft das konkret verlangte Verfahren" (!j.judgment.isEmpty && j.departure == e.departure.id),
    j.effectiveAt.seen s.asOf "Wirksamkeit der konkreten gerichtlichen Verfahrensentscheidung" refs,
    order e.requestedAt j.effectiveAt Moment.noLaterThan "Entscheidung folgt auf das zugehörige Verlangen" refs,
    order j.effectiveAt s.when Moment.noLaterThan "Entscheidung war bei der konkreten Verwertung wirksam" refs,
    p "Das Gericht hat die tatsächlich eingesetzte abweichende Verkaufsweise wirksam bestimmt" j.establishesThisConcreteDifferentMethod refs,
    p "Die rechtliche Reichweite der gerichtlichen Bestimmung erfasst die konkret bezeichneten Verfahrensanforderungen"
      j.determinesEffectOnPreciselyTheListedRequirements refs]

def equitableMethodRules (s : Sale) (e : EquitableMethod) : List (Branch String) :=
  let setup := s.identity
  [branch "1246-participant-may-demand-equitable-variation" [demandSource] s.record.plan
    "Der konkret Beteiligte kann die nach billigem Ermessen den Beteiligteninteressen entsprechende Verkaufsweise verlangen."
    (.all [setup, e.demand s]) e.requestedAt,
   branch "1246-court-decides-where-consensus-was-not-reached" [courtSource] s.record.plan
    "Über das konkret begründete Verlangen entscheidet bei ausgebliebener Einigung das Gericht."
    (.all [setup, e.competent s]) e.requestedAt,
   branch "1246-effective-judicial-order-authorizes-this-variation" [courtSource] s.record.plan
    "Die für diesen Verkauf wirksam bestimmte abweichende Methode ist in dem geprüften Umfang vom Gericht autorisiert."
    (.all [setup, e.authorized s]) (e.courtOrder.map (·.effectiveAt) |>.getD .unknown)]

inductive Variation where
  | noneConfirmed (checkedForThisRealization : Evidence)
  | agreement (a : Agreement)
  | courtDecision (e : EquitableMethod)
  | unknown | disputed
  deriving Repr

private def Variation.allows (v : Variation) (s : Sale) (r : Requirement) : Guard :=
  match v with
  | .noneConfirmed evidence => .deny (p "Rechtlich zugelassene Verfahrensabweichungen sind für diesen Verkauf ausgeschlossen"
      evidence [agreementSource, courtSource])
  | .agreement a =>
    if a.departure.sale != s.record.plan then gap "Vereinbarte Abweichung für den hier geprüften Verkauf" [agreementSource]
    else .all [.check "Die konkrete Verfahrensanforderung ist von der abweichenden Vereinbarung erfasst"
      (a.departure.requirements.contains r), a.valid s]
  | .courtDecision e =>
    if e.departure.sale != s.record.plan then gap "Gerichtliche Verfahrensentscheidung für den hier geprüften Verkauf" [courtSource]
    else .all [.check "Die konkrete Verfahrensanforderung ist von der wirksamen gerichtlichen Entscheidung erfasst"
      (e.departure.requirements.contains r), e.authorized s]
  | .unknown => gap "Wirksam gestattete Abweichung von dieser Verfahrensanforderung" [agreementSource, courtSource]
  | .disputed => p "Geltung der Verfahrensanforderung ist wegen widersprüchlichen Abweichungsbelegen streitig"
    .disputed [agreementSource, courtSource]

private structure Observance where
  compliant : Guard
  defective : Guard

private def assessed (g : Guard) : Observance := ⟨g, .deny g⟩
private def modelOpen (label : String) (refs : List String) (e : Evidence := .unknown) : Observance :=
  ⟨p label e refs, p label e refs⟩
private def Observance.withVariation (o : Observance) (exception : Guard) : Observance :=
  ⟨.any [o.compliant, exception], .all [o.defective, .deny exception]⟩

private def numberObservance (s : Sale) (number : PledgeNumber) : Observance :=
  let refs := [numberDefectSource, OrdinaryPledgeSaleAuthority.necessarySource]
  match number with
  | .onlyOne e =>
    let single := completeness e "Bei diesem isolierten Einzelpfand ist das Aufbringen einer Mehrzahl von Pfändern ausgeschlossen" refs
    ⟨single, .bottom⟩
  | .selected r =>
    if r.portfolio.claim != s.record.authority.claim || r.portfolio.creditor != s.seller || !r.selected.contains s.key.object then
      modelOpen "Die zur Befriedigung vorgesehene Zahl ist für genau diese zusammenhaftenden Pfänder und den geprüften Verkauf zu klären" refs
    else
      let evaluated := OrdinaryPledgeSaleAuthority.selectionRules s.record.authority r
      ⟨guardFor evaluated "1230-proposed-count-of-pledges-is-within-necessary-limit" refs,
        guardFor evaluated "1230-excess-pledges-may-not-be-put-up-for-sale" refs⟩
  | .unknown => modelOpen "Zahl der zur Verwertung gestellten Pfänder im Verhältnis zur notwendigen Zahl" refs
  | .disputed => modelOpen "Zur Verwertung gestellte Pfänderzahl oder ihre Erforderlichkeit ist streitig" refs .disputed

private def publicityObservance (s : Sale) (publicity : Publicity) : Observance :=
  let refs := [publicityDefectSource]
  match s.method with
  | .publicAuction a =>
    if !sameAuctionRecord s a then modelOpen "Bekanntmachung ist für die konkrete Versteigerungsakte zu prüfen" refs else
    match publicity with
    | .unknown => modelOpen "Ordnungsmäßige öffentliche Bekanntmachung dieses Versteigerungstermins" refs
    | .disputed => modelOpen "Durchführung oder Inhalt der öffentlichen Bekanntmachung ist streitig" refs .disputed
    | .omitted e =>
      let omitted := p "Öffentliche Bekanntmachung ist für diesen tatsächlichen Termin ausdrücklich ausgeschlossen" e refs
      ⟨.all [.deny omitted, gap "Vollständige Bekanntmachung ist gesondert zu belegen" refs],
        .all [auctionIdentification s a refs, omitted]⟩
    | .given d =>
      let n := d.announcement
      if d.pledge != s.key || n.sale.thing != s.key.object.thing || n.sale.id != s.record.plan ||
          n.sale.actor != a.plan.executor || n.sale.debt.obligation != s.record.authority.claim then
        modelOpen "Veröffentlichung muss genau diesen Versteigerungstermin und diese Pfandsache betreffen" refs
      else
        let shown := guardFor (OrdinaryPledgeSaleProcedure.publicAnnouncementRules (contextAt s.record a.opened) a.plan d)
          "1237-complete-public-announcement-for-the-auction-kind" refs
        let basis := publicForm s a
        ⟨.all [basis, shown], .all [basis, .deny shown]⟩
  | .market _ | .metal _ | .enforcement _ | .other _ => ⟨.top, .bottom⟩
  | .unknown | .disputed => ⟨methodUnknown s refs, methodUnknown s refs⟩

private def asCompletedAuction (s : Sale) (a : AuctionSession) : OrdinaryPledgeSaleCompletion.CompletedSale :=
  ⟨s.record, s.purchase, s.buyer, s.price, .auction a, s.when, s.actualSaleOfThisThingToThisBuyer, .unknown⟩

private def metalObservance (s : Sale) (r : Review) (provedMetalForm : Guard) : Observance :=
  let refs := [metalDefectSource, OrdinaryPledgeSaleCompletion.metalFloorSource]
  match s.method with
  | .publicAuction a =>
    if !sameAuctionRecord s a then modelOpen "Metallwertanforderung der konkret durchgeführten Versteigerung" refs else
    match r.metalKind with
    | .outside e => ⟨completeness e "Das konkret versteigerte Pfand ist weder als Gold- noch als Silbersache einzuordnen" refs, .bottom⟩
    | .valued v =>
      if v.pledge != s.key then modelOpen "Metallwert muss sich genau auf die verkaufte Pfandsache beziehen" refs
      else
        let found := OrdinaryPledgeSaleCompletion.awardFloorRules (asCompletedAuction s a) v
        ⟨guardFor found "1240-award-meets-the-metal-value-floor" refs,
          guardFor found "1240-award-below-the-metal-value-is-prohibited" refs⟩
    | .unknown => modelOpen "Anwendbarkeit und Einhaltung der Gold- oder Silberwertgrenze beim Zuschlag" refs
    | .disputed => modelOpen "Metallart oder Metallwert beim Zuschlag ist streitig" refs .disputed
  | .metal _ => assessed provedMetalForm
  | .market _ | .enforcement _ | .other _ => ⟨.top, .bottom⟩
  | .unknown | .disputed => ⟨methodUnknown s refs, methodUnknown s refs⟩

private structure CatalogueEntry where
  provision : String
  source : String
  result : Observance

private def catalogue (s : Sale) (r : Review) (v : Variation) : List CatalogueEntry :=
  let (title, ordinary, metal) := protectedForms s r.specialMethod
  let refs := [maturityDefectSource]
  let pledge := reconciledPledge s r.sellerPledgeEvidence refs
  let authority := s.record.authority.guard
  [⟨"1228-2", maturityDefectSource, ⟨.all [pledge, authority], .all [pledge, .deny authority]⟩⟩,
   ⟨"1230-2", numberDefectSource, numberObservance s r.number⟩,
   ⟨"1235", formDefectSource, (assessed (.any [title, ordinary, metal])).withVariation (v.allows s .form)⟩,
   ⟨"1237-1", publicityDefectSource, (publicityObservance s r.publicity).withVariation (v.allows s .publicity)⟩,
   ⟨"1240", metalDefectSource, (metalObservance s r metal).withVariation (v.allows s .metal)⟩]

private def catalogueDefect (entries : List CatalogueEntry) : Guard := .any (entries.map (·.result.defective))
private def lawful (s : Sale) (r : Review) (entries : List CatalogueEntry) : Guard :=
  let refs := [equivalentSource, maturityDefectSource, numberDefectSource, formDefectSource, publicityDefectSource, metalDefectSource]
  .all ([s.scope refs, reconciledPledge s r.sellerPledgeEvidence refs,
    p "Weitere im konkreten Fall einschlägige materiellrechtliche Hindernisse der Verwertung sind eigenständig ausgeschlossen"
      r.independentLegalObstaclesExcluded refs] ++ entries.map (·.result.compliant))

def procedureEffects (s : Sale) (r : Review) (v : Variation) : List (Branch String) :=
  let entries := catalogue s r v
  let refs := entries.map (·.source)
  (entries.map fun e => branch ("1243-unlawful-due-to-" ++ e.provision) [e.source] s.purchase
    s!"Die konkret bezeichnete Pfandveräußerung verletzt den im gesetzlichen Katalog erfassten Verfahrenspunkt {e.provision} und ist deshalb nicht rechtmäßig."
    (.all [s.scope [e.source], e.result.defective]) s.when) ++
  [branch "1243-unlawful-due-to-at-least-one-catalogued-breach" refs s.purchase
    "Wenigstens ein festgestellter Katalogverstoß macht die Veräußerung nicht rechtmäßig."
    (.all [s.scope refs, catalogueDefect entries]) s.when,
   branch "1242-lawful-pledge-realization-under-checked-requirements" (equivalentSource :: refs) s.purchase
    "Die Voraussetzungen der Rechtmäßigkeit der bezeichneten Pfandveräußerung sind im bezeichneten Prüfkontext erfüllt."
    (lawful s r entries) s.when]

inductive ExternallyReviewedSaleRule where
  | release1231 | priorPledge1232 | mode1236 | personalNotice1237 | bidding1239
  deriving Repr

private def ExternallyReviewedSaleRule.label : ExternallyReviewedSaleRule → String
  | .release1231 => "§ 1231"
  | .priorPledge1232 => "§ 1232"
  | .mode1236 => "§ 1236"
  | .personalNotice1237 => "§ 1237 Satz 2"
  | .bidding1239 => "§ 1239"

private def ExternallyReviewedSaleRule.deviation : ExternallyReviewedSaleRule → Option Requirement
  | .mode1236 => some .mode
  | .personalNotice1237 => some .personalNotice
  | .bidding1239 => some .bidding
  | .release1231 | .priorPledge1232 => none

inductive OtherBreach where
  | warningAndMonth (notice : WarningProcedure)
  | cashTerms (terms : SaleTerms)
  | other (sale : String) (rule : ExternallyReviewedSaleRule) (deviationFromStatutoryDefault : Evidence)
  deriving Repr

structure Loss where
  pledge : PledgeKey
  purchase : String
  victim : String
  creditor : String
  otherRule : OtherBreach
  victimProtectedByThisRule : Evidence := .unknown
  faultOfThisPledgeeForThisBreach : Evidence := .unknown
  causedDamage : Evidence := .unknown
  amount : Option Money := none
  deriving Repr

private def otherBreach (s : Sale) (v : Variation) : OtherBreach → String × Guard
  | .warningAndMonth notice =>
    let refs := [damagesSource, OrdinaryPledgeSaleProcedure.warningSource, OrdinaryPledgeSaleProcedure.ordinaryMonthSource]
    let evaluated := OrdinaryPledgeSaleProcedure.warningAndStandstillRules s.record notice
    let observed := Guard.any [guardFor evaluated "1234-one-civil-month-has-elapsed-since-the-warning" refs,
      guardFor evaluated "1234-impracticable-warning-month-has-elapsed-since-first-authority" refs]
    ("§ 1234", .all [p "Der Verkäufer führte die konkrete Veräußerung im gewöhnlichen Verfahren durch" s.record.statutoryOrdinaryProcedureApplies refs,
      .deny observed, .deny (v.allows s .warning)])
  | .cashTerms terms =>
    let refs := [damagesSource, OrdinaryPledgeSaleCompletion.immediateTermSource, OrdinaryPledgeSaleCompletion.forfeitureTermSource]
    if terms.pledge != s.key || terms.sale != s.record.plan then
      ("§ 1238 Abs. 1", gap "Gesetzliche Verkaufsbedingungen für diese konkrete Veräußerung" refs)
    else
      let evaluated := OrdinaryPledgeSaleCompletion.termRules s.record terms
      let observed := Guard.all [guardFor evaluated "1238-concrete-terms-require-immediate-payment" refs,
        guardFor evaluated "1238-concrete-terms-set-forfeiture-on-nonpayment" refs]
      ("§ 1238 Abs. 1", .all [p "Der Verkäufer führte die konkrete Veräußerung im gewöhnlichen Verfahren durch" s.record.statutoryOrdinaryProcedureApplies refs,
        .deny observed, .deny (v.allows s .terms)])
  | .other sale rule evidence =>
    let dutyStillApplies := match rule.deviation with
      | some requirement => Guard.deny (v.allows s requirement)
      | none => Guard.top
    if sale != s.record.plan then
      (rule.label, gap "Gesondert geprüfte Verkaufspflicht und Verfahrensvorgang genau dieser Verwertung" [damagesSource])
    else
      (rule.label, .all [p "Der festgestellte Vorgang weicht für diese Vorschrift von der gesetzlich vorgesehenen Vorgehensweise ab"
        evidence [damagesSource], dutyStillApplies])

def damagesRules (s : Sale) (v : Variation) (l : Loss) : List (Branch String) :=
  let refs := [damagesSource]
  let (provision, violated) := otherBreach s v l.otherRule
  let victimInScope := Guard.all [s.scope refs, s.pledgePosition refs,
    .check "Möglicher Ersatzberechtigter und verpflichteter Pfandgläubiger sind diesem Vorgang und diesem Verstoß zugeordnet"
      (l.pledge == s.key && l.purchase == s.purchase && l.creditor == s.seller && !l.victim.isEmpty && l.victim != s.seller),
    p "Die verletzte Vorschrift schützt in diesem Sachverhalt die konkret bezeichnete Person" l.victimProtectedByThisRule refs,
    violated]
  let attributable := Guard.all [victimInScope,
    p "Den Pfandgläubiger trifft Verschulden gerade hinsichtlich dieses Rechtsverstoßes" l.faultOfThisPledgeeForThisBreach refs]
  let recoverable := Guard.all [attributable,
    p "Der konkret festgestellte Schaden dieser Person beruht auf dem schuldhaften Verstoß" l.causedDamage refs]
  let amount := match l.amount with
    | some m => s!" Im Fall ist ein Betrag von {m.units} {m.currencyUnit} für diesen Schaden angegeben."
    | none => " Der Betrag bleibt offen."
  [branch "1243-culpable-other-procedural-breach-established" refs l.victim
    s!"Dem Pfandgläubiger ist ein schuldhafter Verstoß gegen die andere für den Verkauf geltende Vorschrift {provision} zuzurechnen."
    attributable s.when,
   branch "1243-damages-owed-for-proven-loss-from-other-culpable-breach" refs l.victim
    (s!"Der Pfandgläubiger haftet der bezeichneten Person nach § 1243 Abs. 2 für den konkret verursachten Schaden aus {provision}." ++ amount)
    recoverable]

structure Handover where
  pledge : PledgeKey
  purchase : String
  responsibleDisposer : String
  purchaser : String
  agreement : Observation
  handedOver : Observation
  effectiveAgreementForThisThing : Evidence := .unknown
  transferInPerformanceOfThisTransaction : Evidence := .unknown
  agreementStillAppliesAtHandover : Evidence := .unknown
  formerOwnersTitleStillExistsBeforeHandover : Evidence := .unknown
  deriving Repr

private def Handover.guard (h : Handover) (s : Sale) : Guard :=
  let refs := [equivalentSource, MovablesTitle.deliverySource]
  .all [.check "Dingliche Einigung und Übergabe betreffen genau den Verkauf, dieselbe Sache und denselben Erwerber"
      (h.pledge == s.key && h.purchase == s.purchase && h.purchaser == s.buyer && !h.responsibleDisposer.isEmpty),
    h.agreement.seen s.asOf "Dingliche Einigung im Rahmen dieses konkreten Verkaufs" refs,
    h.handedOver.seen s.asOf "Erwerber erhält Besitz durch Übergabe für die konkrete Veräußerung" refs,
    order s.when h.handedOver Moment.noLaterThan "Übergabe, die den geprüften Eigentumsübergang trägt, liegt beim oder nach dem Pfandverkauf" refs,
    order h.agreement h.handedOver Moment.noLaterThan "Dingliche Einigung liegt beim oder vor dem Besitzerwerb" refs,
    p "Die konkret beteiligte Person hat sich für den Veräußerer mit dem Erwerber wirksam dinglich geeinigt"
      h.effectiveAgreementForThisThing refs,
    p "Übergabe und Besitzwechsel sind derselben wirksamen dinglichen Einigung zugeordnet" h.transferInPerformanceOfThisTransaction refs,
    p "Dingliche Einigung besteht zum Zeitpunkt der körperlichen Übergabe fort" h.agreementStillAppliesAtHandover refs,
    p "Die konkret bezeichnete Eigentümerperson war unmittelbar zuvor Eigentümer der Pfandsache"
      h.formerOwnersTitleStillExistsBeforeHandover refs,
    .check "Bisherige Eigentümerperson steht dem Erwerber als andere Person gegenüber"
      (!s.ownerBeforeSale.isEmpty && s.ownerBeforeSale != s.buyer)]

structure RightAtAcquisition where
  pledge : PledgeKey
  right : String
  holder : String
  rightExistedOnThisThingImmediatelyBeforeAcquisition : Evidence := .unknown
  deriving Repr

structure PriorityEntry where
  pledge : String
  thisUsufructOutranksThatPledge : Evidence := .unknown
  deriving Repr

structure PriorityReview where
  entries : List PriorityEntry := []
  relevantPledgesCompletelyRecorded : Evidence := .unknown
  deriving Repr

inductive RightKind where
  | pledge
  | usufruct (priority : PriorityReview)
  deriving Repr

structure LawfulRight where
  right : RightAtAcquisition
  kind : RightKind
  deriving Repr

private def RightAtAcquisition.scope (r : RightAtAcquisition) (s : Sale) (refs : List String) : Guard := .all [
  .check "Konkretes belastendes Recht und Rechtsträger sind dieser Pfandsache zugeordnet"
    (r.pledge == s.key && !r.right.isEmpty && !r.holder.isEmpty),
  p "Das konkrete Pfandrecht oder der konkret bezeichnete Nießbrauch bestand beim Eigentumsübergang"
    r.rightExistedOnThisThingImmediatelyBeforeAcquisition refs]

private def PriorityReview.superiorToAll (r : PriorityReview) (s : Sale) : Guard :=
  let refs := [superiorUsufructSource]
  let ranks (e : PriorityEntry) : Guard :=
    if e.pledge.isEmpty || (r.entries.filter (·.pledge == e.pledge)).length > 1 then
      p "Rangbeleg zu demselben konkreten Pfandrecht erfordert Zuordnung oder Abgleich" .disputed refs
    else p s!"Der Nießbrauch geht dem Pfandrecht {e.pledge} im Rang vor" e.thisUsufructOutranksThatPledge refs
  .all ((r.entries.map ranks) ++
    [completeness r.relevantPledgesCompletelyRecorded "Alle bei diesem Eigentumsübergang relevanten Pfandrechte sind tatsächlich erfasst" refs,
     if r.entries.any (·.pledge == s.key.id) then .top else gap "Rang im Verhältnis zum veräußerungsgegenständlichen Pfandrecht" refs])

private def lawfulRightEffects (s : Sale) (when : Observation) (acquired : Guard) (r : LawfulRight) : List (Branch String) :=
  match r.kind with
  | .pledge =>
    let refs := [extinguishedPledgeSource]
    [branch "1242-specific-pledge-extinguished-even-if-known" refs r.right.right
      s!"Das Pfandrecht {r.right.right} von {r.right.holder} erlischt beim gesetzlich getragenen Eigentumswechsel. Kenntnis des Erwerbers ist dafür unerheblich."
      (.all [acquired, r.right.scope s refs]) when]
  | .usufruct priority =>
    let refs := [extinguishedUsufructSource, superiorUsufructSource]
    let core := Guard.all [acquired, r.right.scope s refs]
    let outranks := priority.superiorToAll s
    [branch "1242-specific-usufruct-extinguished" refs r.right.right
      s!"Der Nießbrauch {r.right.right} erlischt. Er geht nach den konkreten Rangbelegen wenigstens einem der Pfandrechte nicht vor."
      (.all [core, .deny outranks]) when,
     branch "1242-usufruct-superior-to-every-pledge-retained" [superiorUsufructSource] r.right.right
      s!"Der Nießbrauch {r.right.right} bleibt bestehen, weil er nach der vollständigen Rangprüfung allen Pfandrechten vorgeht."
      (.all [core, outranks]) when]

def lawfulAcquisitionRules (s : Sale) (r : Review) (v : Variation) (h : Handover)
    (rights : List LawfulRight := []) : List (Branch String) :=
  let when := h.handedOver
  let acquired := Guard.all [lawful s r (catalogue s r v), h.guard s]
  let award := match s.method with
    | .publicAuction a => Guard.all [auctionIdentification s a [successfulPledgeeSource],
      .check "In der konkret bezeichneten Versteigerung erhält der Pfandgläubiger selbst den Zuschlag" (s.buyer == s.seller)]
    | .unknown | .disputed => methodUnknown s [successfulPledgeeSource]
    | _ => .bottom
  [branch "1242-buyer-acquires-by-lawful-realization-as-from-owner" [equivalentSource, MovablesTitle.deliverySource] s.key.object.thing
    s!"Mit der wirksamen dinglichen Einigung und Übergabe erhält {s.buyer} Eigentum wie von {s.ownerBeforeSale}."
    acquired when,
   branch "1242-former-owners-title-ends-by-lawful-realization" [equivalentSource] s.ownerBeforeSale
    s!"Mit dem nachgewiesenen rechtmäßigen Erwerb durch {s.buyer} endet das Eigentum von {s.ownerBeforeSale} an der konkreten Sache."
    acquired when,
   branch "1242-same-acquisition-rule-when-pledgee-won-auction" [successfulPledgeeSource, equivalentSource] s.key.object.thing
    "Die Eigentumszuordnung gilt unter denselben Voraussetzungen bei einem Zuschlag an den Pfandgläubiger."
    (.all [acquired, award]) when] ++ rights.flatMap (lawfulRightEffects s when acquired)

structure DefectKnowledge where
  pledge : PledgeKey
  purchase : String
  buyer : String
  whenExamined : Observation
  lackOfLienKnown : Evidence := .unknown
  lackOfLienUnknownThroughGrossNegligence : Evidence := .unknown
  lawfulnessDefectKnown : Evidence := .unknown
  lawfulnessDefectUnknownThroughGrossNegligence : Evidence := .unknown
  deriving Repr

private def DefectKnowledge.atIssue (k : DefectKnowledge) (s : Sale) (when : Observation)
    (lackOfLien : Bool) : Guard :=
  let refs := [goodFaithTitleSource, MovablesTitle.knowledgeSource]
  if k.pledge != s.key || k.purchase != s.purchase || k.buyer != s.buyer then
    gap "Kenntnisprüfung für exakt diese Sache, Veräußerung und diesen Erwerber" refs
  else
    match k.whenExamined, when with
    | .occurred f, .occurred t =>
      if !same f t then gap "Kenntnis oder grob fahrlässige Unkenntnis zum rechtlich maßgeblichen Erwerbszeitpunkt" refs
      else if lackOfLien then .any [p "Erwerber kannte das fehlende Pfandrecht" k.lackOfLienKnown refs,
        p "Das fehlende Pfandrecht blieb dem Erwerber infolge grober Fahrlässigkeit unbekannt" k.lackOfLienUnknownThroughGrossNegligence refs]
      else .any [p "Erwerber kannte den festgestellten Rechtmäßigkeitsmangel" k.lawfulnessDefectKnown refs,
        p "Der festgestellte Rechtmäßigkeitsmangel blieb dem Erwerber infolge grober Fahrlässigkeit unbekannt" k.lawfulnessDefectUnknownThroughGrossNegligence refs]
    | .disputed, _ | _, .disputed => p "Bezugszeitpunkt des Gutglaubensbelegs ist streitig" .disputed refs
    | _, _ => gap "Bezug des Gutglaubensbelegs zur konkret einschlägigen Erwerbszeit" refs

structure CorrespondingTransfer where
  case : MovablesTitle.Basic
  path : MovablesTitle.Path
  purchase : String
  formerOwnerRemainsUntilTransfer : Evidence := .unknown
  goodFaith : DefectKnowledge
  independentAcquisitionObstacleExcluded : Evidence := .unknown
  effectsThisParticularPledgeSale : Evidence := .unknown
  deriving Repr

private def CorrespondingTransfer.scope (f : CorrespondingTransfer) (s : Sale) (event : Observation) : Guard :=
  let refs := [goodFaithTitleSource]
  let c := f.case.context
  .all [.check "Verfügung des auftretenden Pfandgläubigers betrifft den bezeichneten Erwerber und denselben Gegenstand"
      (f.purchase == s.purchase && c.object.key == s.key.object && c.seller == s.seller && c.buyer == s.buyer),
    order s.when event Moment.noLaterThan "Für den entsprechenden Eigentumserwerb maßgeblicher Vorgang liegt bei oder nach dem Verkauf" refs,
    event.seen s.asOf "Für den konkreten Weg §§ 932 bis 934 maßgeblicher Erwerbszeitpunkt" refs,
    .check "Der durch die Veräußerung betroffene Eigentümer ist als eine vom Erwerber verschiedene Person bezeichnet"
      (!s.ownerBeforeSale.isEmpty && s.ownerBeforeSale != s.buyer && s.ownerBeforeSale != s.seller),
    p "Das bezeichnete Eigentum bestand bis unmittelbar vor dem geprüften dinglichen Erwerb fort" f.formerOwnerRemainsUntilTransfer refs,
    p "Die konkrete dingliche Verfügung wurde in Durchführung genau dieses Pfandverkaufs vorgenommen"
      f.effectsThisParticularPledgeSale refs,
    p "Für den entsprechenden dinglichen Erwerb sind weitere im konkreten Fall zu prüfende Hindernisse ausgeschlossen"
      f.independentAcquisitionObstacleExcluded refs]

private def effectByAnalogy (s : Sale) (f : CorrespondingTransfer) (base : Guard) (missing unlawful : Guard)
    (title : Branch MovablesTitle.Acquisition) : Branch MovablesTitle.Acquisition :=
  let a := title.outcome
  let t := a.event
  let basis := a.goodFaithPrerequisites.getD (gap "Erwerbsvoraussetzungen des entsprechenden dinglichen Weges" [goodFaithTitleSource])
  let badFaith := Guard.any [.all [missing, f.goodFaith.atIssue s t true], .all [unlawful, f.goodFaith.atIssue s t false]]
  let refs := [goodFaithTitleSource, missingPledgeSource, unlawfulSaleSource, MovablesTitle.knowledgeSource]
  ⟨"1244-" ++ title.id, (refs ++ title.sources.filter (fun ref => ![MovablesTitle.lossOwnerSource, MovablesTitle.lossPossessorSource,
      MovablesTitle.cashSource, MovablesTitle.auctionSource].contains ref)).eraseDups,
    title.subject, a, .all [base, f.scope s t, basis, .deny badFaith], tick t⟩

private def resultText (s : Sale) (effect : MovablesTitle.RightEffect) : String :=
  let right := effect.right
  match effect.status with
  | .extinct => s!"Das konkret bezeichnete Recht {right} erlischt beim entsprechenden Erwerb nach § 936."
  | .protectedByKnowledge => s!"Das Recht {right} bleibt gegenüber {s.buyer} wegen Kenntnis oder grob fahrlässiger Unkenntnis bestehen."
  | .protectedByThirdPossession => s!"Das Recht {right} des bezeichneten dritten Besitzers bleibt bestehen."
  | .protectedByPriorPossessionOrigin => s!"Das Recht {right} bleibt in der konkreten Vorbesitzkonstellation bestehen."
  | .stillRequiresPossession => s!"Für das Erlöschen des Rechts {right} ist der Erwerb des Besitzes aufgrund dieser Veräußerung noch erforderlich."

def goodFaithRules (s : Sale) (r : Review) (v : Variation)
    (transfer : CorrespondingTransfer) (rights : List MovablesTitle.ThirdPartyRight := []) : List (Branch String) :=
  let refs := [missingPledgeSource, unlawfulSaleSource, titleFormSource, statutoryFormSource, metalFormSource]
  let actual := s.scope refs
  let missing := absentPledge s r.sellerPledgeEvidence
  let unlawful := catalogueDefect (catalogue s r v)
  let (titleForm, ordinary, metal) := protectedForms s r.specialMethod
  let protectedForm := Guard.any [titleForm, ordinary, metal]
  let scope := Guard.all [actual, .any [missing, unlawful], protectedForm]
  let candidates := (MovablesTitle.acquisitions transfer.case transfer.path).filter (·.outcome.mode == .goodFaith)
  [branch "1244-purported-sale-without-sellers-pledge-right" [missingPledgeSource] s.purchase
    "Die Sache wurde als Pfand verkauft, obwohl dem konkret auftretenden Veräußerer das Pfandrecht fehlte."
    (.all [actual, missing]) s.when,
   branch "1244-sale-violates-a-legality-requirement" [unlawfulSaleSource] s.purchase
    "Die tatsächliche Pfandveräußerung verletzt eine für ihre Rechtmäßigkeit erhebliche Vorschrift."
    (.all [actual, unlawful]) s.when,
   branch "1244-actually-sold-through-enforcement-procedure" [titleFormSource] s.purchase
    "Die konkrete Veräußerung erfolgte in dem durch den vollstreckbaren Titel ermöglichten Verfahren."
    (.all [actual, titleForm]) s.when,
   branch "1244-actual-sale-qualifies-under-1235" [statutoryFormSource] s.purchase
    "Die gesetzliche Verkaufsform nach § 1235 ist bei der tatsächlichen Veräußerung nachgewiesen."
    (.all [actual, ordinary]) s.when,
   branch "1244-actual-sale-qualifies-under-1240-2" [metalFormSource] s.purchase
    "Die tatsächliche freihändige Veräußerung erfüllt die besonderen Anforderungen nach § 1240 Abs. 2."
    (.all [actual, metal]) s.when,
   branch "1244-corresponding-good-faith-provisions-applicable" (goodFaithTitleSource :: goodFaithRightsSource :: refs) s.purchase
    "Wegen fehlenden Pfandrechts oder eines Rechtmäßigkeitsmangels bei zugleich gesetzlich geschützter Verkaufsform sind die Gutglaubensregeln entsprechend anzuwenden."
    scope s.when] ++
  candidates.flatMap fun candidate =>
    let acquired := effectByAnalogy s transfer scope missing unlawful candidate
    let t := acquired.outcome.event
    [branch acquired.id acquired.sources s.key.object.thing
      s!"{s.buyer} erwirbt Eigentum über den konkret belegten entsprechenden Gutglaubensweg."
      acquired.guard t,
     branch (acquired.id ++ "-former-owner-loses-title") acquired.sources s.ownerBeforeSale
      s!"Das Eigentum von {s.ownerBeforeSale} endet mit dem entsprechend geschützten Erwerb durch {s.buyer}."
      acquired.guard t] ++
    rights.flatMap (fun right => (MovablesTitle.thirdPartyEffects transfer.case.context right acquired).map fun effect =>
      branch effect.id (goodFaithRightsSource :: effect.sources) right.id (resultText s effect.outcome) effect.guard effect.outcome.event)

private def instant (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2032 month day, second⟩
private def on (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) (second : Fin 86400 := 0) : Observation :=
  .occurred (instant month day second)
private def horizon := instant 7 25
private def creditor := "Fara"
private def formerOwner := "Milan"
private def buyer := "Toni"
private def borrower := "Jule"
private def bidderThird := "Janine"
private def claimant := "Dana"
private def claim := "Gesicherte Forderung K12"
private def amount : Money := ⟨8500, "Cent"⟩
private def dueSince := on 1 10
private def saleAt := on 7 13 35000
private def deliveryAt := on 7 14
private def good := "Recht P2"
private def object : MovablesTitle.Object := ⟨⟨"Bewegliche Pfandsache J42", .movable⟩, none⟩
private def anotherObject : MovablesTitle.Object := ⟨⟨"Weitere Pfandsache J43", .movable⟩, none⟩

private def backedBy (subject : MovablesTitle.Object) (name : String) : MovablePledges.PledgeCase := {
  context := ⟨name, subject, formerOwner, creditor, horizon, .yes,
    [⟨subject.key, instant 1 2, .before, .ownership formerOwner, .yes⟩,
     ⟨subject.key, instant 1 2, .before, .directPossession formerOwner, .yes⟩,
     ⟨subject.key, instant 1 2, .atTime, .directPossession creditor, .yes⟩]⟩
  claim := ⟨claim, borrower, creditor, .yes, .present .yes⟩
  agreement := ⟨⟨subject.key, formerOwner, creditor, on 1 1, .yes⟩, claim, .yes, .yes⟩
  route := .delivery ⟨⟨subject.key, formerOwner, creditor, on 1 2, .yes⟩, .pledgor, .yes, .yes⟩ }

private def principal := backedBy object "Pfand J42"
private def second := backedBy anotherObject "Pfand J43"
private def actAsCreditor (f : MovablePledges.PledgeCase) (when : Observation) : SaleAuthority :=
  ⟨⟨f, .byOwner, when, creditor, .yes⟩, { pledge := f.context.id, claim, exactClaimStillSecuredInThisReview := .yes },
    .originallyForMoney .yes, ⟨claim, claim, .part, ⟨8800, "Cent"⟩, dueSince, .yes⟩⟩
private def proposal (plan : String) (when : Observation) : ProposedSale :=
  ⟨actAsCreditor principal when, plan, when, formerOwner, .yes, .yes, ⟨8800, "Cent"⟩, .yes⟩
private def publicProposal := proposal "Verwertung V42" saleAt
private def auction (c : ProposedSale) (started closed : Observation) : AuctionSession :=
  ⟨⟨c.key, c.plan, bidderThird, started, .onsite "Raum R4" .yes .yes, .yes⟩, "Termin " ++ c.plan, started, closed, .yes⟩
private def publicAuction := auction publicProposal (on 7 13 33000) (on 7 13 37000)
private def sale : Sale := ⟨publicProposal, "Kauf K42", buyer, formerOwner, amount, .publicAuction publicAuction, .yes, .yes⟩
private def asTick (o : Observation) : Tick := (tick o).getD 0
private def publicNotice : PublicDisclosure := ⟨sale.key, {
  sale := ⟨⟨claim, "Geld", "Forderung K12", borrower, creditor⟩, object.thing.id, sale.record.plan, bidderThird, asTick publicAuction.opened⟩
  published := ⟨"Bekanntmachung V42-B", asTick (on 7 6), .yes⟩
  publicForThisAuction := .yes
  generallyDesignatesThing := .yes
  time := .found (tick publicAuction.opened)
  venue := .found (some "Raum R4")
  access := .found none }⟩
private def healthyReview : Review := ⟨.onlyOne .yes, .given publicNotice, .outside .yes, none, .yes, none⟩
private def badPublicity : Review := { healthyReview with publicity := .omitted .yes }
private def correctNoticeOfIndividual := OrdinaryPledgeSaleProcedure.IndividualNotice.mk sale.key sale.record.plan formerOwner
  (.owner .yes) (on 7 8) .yes .unknown .no
private def ordinary : Variation := .noneConfirmed .yes
private def handed : Handover := ⟨sale.key, sale.purchase, bidderThird, buyer, saleAt, deliveryAt, .yes, .yes, .yes, .yes⟩
private def juniorPledge : LawfulRight := ⟨⟨sale.key, good, claimant, .yes⟩, .pledge⟩
private def superiorUse : LawfulRight := ⟨⟨sale.key, "Nießbrauch N4", claimant, .yes⟩,
  .usufruct ⟨[⟨sale.key.id, .yes⟩, ⟨good, .yes⟩], .yes⟩⟩
private def inferiorUse : LawfulRight := { superiorUse with kind := .usufruct ⟨[⟨sale.key.id, .no⟩], .no⟩ }
private def openUse : LawfulRight := { superiorUse with kind := .usufruct ⟨[⟨sale.key.id, .yes⟩], .no⟩ }
private def thirdRight : MovablesTitle.ThirdPartyRight := ⟨good, claimant, object.key, .yes, none⟩
private def insufficient := { publicProposal.authority with maturity := { publicProposal.authority.maturity with dueSince := on 7 15 } }
private def tooMany : SelectionForSale :=
  let first := actAsCreditor principal saleAt
  let last := actAsCreditor second saleAt
  ⟨⟨"Gemeinsames Pfandverhältnis M42", claim, creditor, saleAt, .yes, .yes⟩,
    [⟨"Gemeinsames Pfandverhältnis M42", first.security, first.activation, .yes⟩,
     ⟨"Gemeinsames Pfandverhältnis M42", last.security, last.activation, .yes⟩],
    [object.key, anotherObject.key], .ordinary .yes, .no⟩
private def lowMetal : MetalValuation := ⟨sale.key, "Goldwert G42", .gold, ⟨8600, "Cent"⟩, saleAt, .yes⟩
private def nonPublic : Sale := { sale with method := .other "Freihändig ohne gesetzliche Verkaufsform" }
private def improperlyPledged : Sale := { sale with record := { sale.record with authority := {
  sale.record.authority with security := { sale.record.authority.security with holdsExactPledgeAtTime := .no } } } }
private def claimantHasNoPledge : PledgeAssessment := ⟨sale.key, creditor, saleAt, .yes⟩
private def validTitle : EnforcementTitle := ⟨sale.key, sale.record.plan, "Titel T9", formerOwner, on 7 1, .yes, .yes⟩
private def titleSale : Sale := { improperlyPledged with method := .enforcement ⟨validTitle, .yes⟩ }

private def earlierProposal := proposal "Versteigerung V17" (on 7 10 35000)
private def earlierAuction := auction earlierProposal (on 7 10 33000) (on 7 10 37000)
private def freeProposal := proposal "Gold-Freiverkauf V18" saleAt
private def freeMetal : MetalAfterAuction := ⟨earlierProposal, earlierAuction, ⟨[], .yes⟩,
  ⟨earlierProposal.key, "Früherer Goldwert V17", .gold, amount, earlierAuction.closed, .yes⟩,
  ⟨freeProposal.key, "Goldwert V18", .gold, amount, saleAt, .yes⟩,
  ⟨earlierAuction.id, freeProposal, bidderThird, amount, .yes, .unknown⟩⟩
private def metalSale : Sale := { sale with record := freeProposal, method := .metal freeMetal }

private def badTerms : SaleTerms := ⟨sale.key, sale.record.plan, .yes, .no⟩
private def loss : Loss := ⟨sale.key, sale.purchase, formerOwner, creditor, .cashTerms badTerms, .yes, .yes, .yes, some ⟨300, "Cent"⟩⟩

private def appliedTransfer (s : Sale) (knowsRight : Evidence) : CorrespondingTransfer :=
  let knowledge : DefectKnowledge := ⟨s.key, s.purchase, s.buyer, deliveryAt, .no, .no, .no, .no⟩
  let context : MovablesTitle.Context := ⟨s.purchase, object, s.seller, s.buyer, horizon, .yes,
    [⟨object.key, instant 7 14, .before, .ownership s.seller, .no⟩,
     ⟨object.key, instant 7 14, .before, .rightBurden good claimant, .yes⟩,
     ⟨object.key, instant 7 14, .atTime, .rightKnown s.buyer good, knowsRight⟩,
     ⟨object.key, instant 7 14, .atTime, .rightGrossNegligence s.buyer good, .no⟩]⟩
  let agreement : MovablesTitle.Act := ⟨object.key, s.seller, s.buyer, s.when, .yes⟩
  let handover : MovablesTitle.Act := ⟨object.key, s.seller, s.buyer, deliveryAt, .yes⟩
  ⟨⟨context, agreement, .yes, {}⟩, .delivery handover, s.purchase, .yes, knowledge, .yes, .yes⟩

private def usingConstitutum : CorrespondingTransfer :=
  let f := appliedTransfer sale .no
  let c := f.case.context
  let sellerAtArrangement : MovablesTitle.Fact := ⟨object.key, instant 7 13 35000, .before, .directPossession creditor, .yes⟩
  let sellerDoesNotOwn : MovablesTitle.Fact := ⟨object.key, instant 7 13 35000, .before, .ownership creditor, .no⟩
  { f with
    case := { f.case with context := { c with facts := sellerAtArrangement :: sellerDoesNotOwn :: c.facts } }
    path := .constitutum ⟨⟨object.key, creditor, buyer, saleAt, .yes⟩, .yes, some ⟨object.key, creditor, buyer, deliveryAt, .yes⟩⟩ }

private def usingAssignment (sellerIsIndirect : Evidence) : CorrespondingTransfer :=
  let f := appliedTransfer sale .no
  let c := f.case.context
  let atAssignment := instant 7 13 35000
  let facts : List MovablesTitle.Fact := [⟨object.key, atAssignment, .before, .indirectPossession creditor, sellerIsIndirect⟩,
    ⟨object.key, atAssignment, .before, .directPossession claimant, .yes⟩,
    ⟨object.key, atAssignment, .before, .ownership creditor, .no⟩]
  { f with
    case := { f.case with context := { c with facts := facts ++ c.facts } }
    path := .assignment ⟨⟨object.key, creditor, buyer, saleAt, .yes⟩, claimant,
      some ⟨object.key, claimant, buyer, deliveryAt, .yes⟩⟩
    goodFaith := if sellerIsIndirect == .yes then { f.goodFaith with whenExamined := saleAt } else f.goodFaith }

private def differentPublicity : Departure := ⟨sale.record.plan, "Abweichung A23", [.publicity], .yes⟩
private def agreementAt := on 6 1
private def consent : Consent := ⟨sale.key, good, differentPublicity.id, claimant, creditor, on 6 2, .yes⟩
private def affected : AffectedRight := ⟨sale.key, good, claimant, creditor, .yes, .yes, some consent⟩
private def certifiedAgreement : Agreement := ⟨differentPublicity, formerOwner, creditor, agreementAt, .yes, .yes, .yes,
  [affected], .yes, some (actAsCreditor principal agreementAt)⟩
private def tooEarly : Agreement := { certifiedAgreement with
  madeAt := on 1 4
  authorityAtWaiver := some (actAsCreditor principal (on 1 4)) }
private def separateNoticeVariation : Agreement := { certifiedAgreement with
  departure := { differentPublicity with requirements := [.personalNotice] }
  relevantRights := [] }
private def personalNoticeLoss : Loss := { loss with otherRule := .other sale.record.plan .personalNotice1237 .yes }
private def request : EquitableMethod := ⟨⟨sale.record.plan, "Gerichtlich abweichende Methode A24", [.form], .yes⟩,
  formerOwner, on 6 8, .yes, .yes, .yes, some ⟨"Gerichtlich abweichende Methode A24", "Gerichtsbeschluss B9", on 7 1, .yes, .yes⟩⟩

private def get (xs : List (Branch String)) (id : String) : Option (Branch String) := xs.find? (·.id == id)
private def supported (xs : List (Branch String)) (id : String) : Bool := ((get xs id).map (·.supported)).getD false
private def refuted (xs : List (Branch String)) (id : String) : Bool := ((get xs id).map (·.guard.established false)).getD false
private def unresolved (xs : List (Branch String)) (id : String) : Bool :=
  ((get xs id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def event (xs : List (Branch String)) (id : String) : Option Tick := (get xs id).bind (·.eventAt)
private def acquired := "1242-buyer-acquires-by-lawful-realization-as-from-owner"
private def lost := "1242-former-owners-title-ends-by-lawful-realization"
private def ownsByFaith := "1244-932-delivery-good-faith"
private def extinctPledge := "1242-specific-pledge-extinguished-even-if-known"
private def survivesUse := "1242-usufruct-superior-to-every-pledge-retained"
private def extinctUse := "1242-specific-usufruct-extinguished"
private def legality := "1242-lawful-pledge-realization-under-checked-requirements"
private def anotherDefect := "1243-damages-owed-for-proven-loss-from-other-culpable-breach"
private def consentValid := "1245-affected-rights-and-waiver-constraints-satisfied"

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

theorem lawfulTransferChangesOwnershipAndExtinguishesSpecificPledgeAtHandover :
    supported (lawfulAcquisitionRules sale healthyReview ordinary handed [juniorPledge]) acquired = true ∧
    supported (lawfulAcquisitionRules sale healthyReview ordinary handed [juniorPledge]) lost = true ∧
    supported (lawfulAcquisitionRules sale healthyReview ordinary handed [juniorPledge]) extinctPledge = true ∧
    (event (lawfulAcquisitionRules sale healthyReview ordinary handed [juniorPledge]) extinctPledge == tick deliveryAt) = true ∧
    unresolved (lawfulAcquisitionRules sale healthyReview ordinary { handed with handedOver := .unknown }) acquired = true ∧
    supported (lawfulAcquisitionRules { sale with buyer := creditor } healthyReview ordinary { handed with purchaser := creditor })
      "1242-same-acquisition-rule-when-pledgee-won-auction" = true := by decide

theorem aUsufructSurvivesOnlyWhenEveryRelevantPledgeIsJuniorInTheReviewedCase :
    supported (lawfulAcquisitionRules sale healthyReview ordinary handed [superiorUse]) survivesUse = true ∧
    refuted (lawfulAcquisitionRules sale healthyReview ordinary handed [superiorUse]) extinctUse = true ∧
    supported (lawfulAcquisitionRules sale healthyReview ordinary handed [inferiorUse]) extinctUse = true ∧
    unresolved (lawfulAcquisitionRules sale healthyReview ordinary handed [openUse]) survivesUse = true ∧
    unresolved (lawfulAcquisitionRules sale healthyReview ordinary handed [openUse]) extinctUse = true := by decide

theorem catalogueBindsEachDefectToThisRealization :
    supported (procedureEffects { sale with record := { sale.record with authority := insufficient } } healthyReview ordinary)
      "1243-unlawful-due-to-1228-2" = true ∧
    supported (procedureEffects sale { healthyReview with number := .selected tooMany } ordinary) "1243-unlawful-due-to-1230-2" = true ∧
    supported (procedureEffects nonPublic healthyReview ordinary) "1243-unlawful-due-to-1235" = true ∧
    supported (procedureEffects sale badPublicity ordinary) "1243-unlawful-due-to-1237-1" = true ∧
    unresolved (procedureEffects sale { healthyReview with publicity := .unknown } ordinary) "1243-unlawful-due-to-1237-1" = true ∧
    supported (procedureEffects sale { healthyReview with metalKind := .valued lowMetal } ordinary) "1243-unlawful-due-to-1240" = true := by decide

theorem publicNoticeDefectDefeatsLawfulAcquisitionButCanLeaveGoodFaithAcquisition :
    refuted (lawfulAcquisitionRules sale badPublicity ordinary handed [juniorPledge]) acquired = true ∧
    refuted (lawfulAcquisitionRules sale badPublicity ordinary handed [juniorPledge]) extinctPledge = true ∧
    supported (goodFaithRules sale badPublicity ordinary (appliedTransfer sale .yes) [thirdRight]) ownsByFaith = true ∧
    supported (goodFaithRules sale badPublicity ordinary (appliedTransfer sale .yes) [thirdRight])
      (ownsByFaith ++ "-former-owner-loses-title") = true ∧
    supported (goodFaithRules sale badPublicity ordinary (appliedTransfer sale .yes) [thirdRight])
      (ownsByFaith ++ "-at-title-known-right") = true ∧
    supported (goodFaithRules sale badPublicity ordinary (appliedTransfer sale .no) [thirdRight])
      (ownsByFaith ++ "-at-title-extinct") = true ∧
    refuted (goodFaithRules nonPublic badPublicity ordinary (appliedTransfer nonPublic .no)) ownsByFaith = true := by decide

theorem correspondingTransferChecksDefectKnowledgeAtItsOwnLegalMoment :
    let f := appliedTransfer sale .no
    refuted (goodFaithRules sale badPublicity ordinary { f with goodFaith := { f.goodFaith with lawfulnessDefectKnown := .yes } }) ownsByFaith = true ∧
    unresolved (goodFaithRules sale badPublicity ordinary { f with goodFaith := { f.goodFaith with whenExamined := saleAt } }) ownsByFaith = true ∧
    supported (goodFaithRules sale badPublicity ordinary usingConstitutum) "1244-933-constitutum-good-faith" = true ∧
    supported (goodFaithRules sale badPublicity ordinary (usingAssignment .yes)) "1244-934-assignment-indirect-good-faith" = true ∧
    supported (goodFaithRules sale badPublicity ordinary (usingAssignment .no)) "1244-934-assignment-third-good-faith" = true := by decide

theorem actualStatutorySaleFormsProceedIndependentlyFromProofOfTheSellersPledge :
    supported (goodFaithRules improperlyPledged { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary (appliedTransfer improperlyPledged .no))
      "1244-purported-sale-without-sellers-pledge-right" = true ∧
    supported (goodFaithRules improperlyPledged { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary (appliedTransfer improperlyPledged .no)) ownsByFaith = true ∧
    supported (goodFaithRules titleSale { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary (appliedTransfer titleSale .no)) ownsByFaith = true ∧
    refuted (goodFaithRules { titleSale with method := .enforcement ⟨validTitle, .no⟩ } { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary
      (appliedTransfer titleSale .no)) ownsByFaith = true ∧
    supported (goodFaithRules metalSale healthyReview ordinary (appliedTransfer metalSale .no)) "1244-actual-sale-qualifies-under-1240-2" = true := by decide

theorem inconsistentLienOrWrongSaleEvidenceDoesNotEstablishTransfer :
    let inconsistent := { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge }
    let transfer := appliedTransfer sale .no
    let foreignAuction := { publicAuction with plan := { publicAuction.plan with sale := "Fremde Verwertung" } }
    unresolved (lawfulAcquisitionRules sale inconsistent ordinary handed) acquired = true ∧
    unresolved (goodFaithRules sale inconsistent ordinary transfer) ownsByFaith = true ∧
    unresolved (goodFaithRules sale badPublicity ordinary { transfer with effectsThisParticularPledgeSale := .unknown }) ownsByFaith = true ∧
    unresolved (procedureEffects { sale with method := .publicAuction foreignAuction } badPublicity ordinary)
      "1243-unlawful-due-to-1235" = true ∧
    unresolved (procedureEffects { sale with method := .publicAuction foreignAuction } badPublicity ordinary)
      "1243-unlawful-due-to-1237-1" = true := by decide

theorem otherCulpableBreachCanGiveDamagesAlongsideLawfulTitle :
    supported (damagesRules sale ordinary loss) anotherDefect = true ∧
    supported (lawfulAcquisitionRules sale healthyReview ordinary handed) acquired = true ∧
    refuted (damagesRules sale ordinary { loss with faultOfThisPledgeeForThisBreach := .no }) anotherDefect = true ∧
    unresolved (damagesRules sale ordinary { loss with causedDamage := .unknown }) anotherDefect = true := by decide

theorem damagesRequireTheSameOtherDutyToRemainApplicableDespiteVariation :
    refuted (damagesRules sale (.agreement separateNoticeVariation) personalNoticeLoss) anotherDefect = true ∧
    supported (damagesRules sale ordinary personalNoticeLoss) anotherDefect = true ∧
    supported (damagesRules sale (.agreement separateNoticeVariation) { loss with otherRule := .other sale.record.plan .mode1236 .yes }) anotherDefect = true ∧
    supported (damagesRules sale (.agreement separateNoticeVariation) { loss with otherRule := .other sale.record.plan .release1231 .yes }) anotherDefect = true ∧
    unresolved (damagesRules sale ordinary { loss with otherRule := .other "Fremde Verwertung" .personalNotice1237 .yes }) anotherDefect = true ∧
    unresolved (damagesRules sale (.agreement { separateNoticeVariation with departure := { separateNoticeVariation.departure with sale := "Fremde Verwertung" } })
      personalNoticeLoss) anotherDefect = true := by decide

theorem timelyProtectedWaiverNeedsConsentAddressedToItsBeneficiary :
    supported (agreementRules sale certifiedAgreement) consentValid = true ∧
    supported (agreementRules sale certifiedAgreement) "1245-third-party-consent-legally-addressed-and-irrevocable" = true ∧
    supported (lawfulAcquisitionRules sale badPublicity (.agreement certifiedAgreement) handed) acquired = true ∧
    unresolved (agreementRules sale { certifiedAgreement with relevantRights := [{ affected with consent := none }] }) consentValid = true ∧
    refuted (agreementRules sale { certifiedAgreement with relevantRights := [{ affected with consent := some { consent with recipient := formerOwner } }] }) consentValid = true ∧
    supported (agreementRules sale tooEarly) "1245-protected-waiver-not-yet-available" = true ∧
    refuted (lawfulAcquisitionRules sale badPublicity (.agreement tooEarly) handed) acquired = true := by decide

theorem equitableDemandCourtCompetenceAndEffectiveOrderAreSeparate :
    supported (equitableMethodRules nonPublic request) "1246-participant-may-demand-equitable-variation" = true ∧
    supported (equitableMethodRules nonPublic { request with equitableInInterestsOfParticipants := .unknown, courtOrder := none })
      "1246-court-decides-where-consensus-was-not-reached" = true ∧
    unresolved (equitableMethodRules nonPublic { request with courtOrder := none })
      "1246-effective-judicial-order-authorizes-this-variation" = true ∧
    supported (lawfulAcquisitionRules nonPublic healthyReview (.courtDecision request) handed) acquired = true := by decide

private def scenario (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"OE-" ++ id, description, findings, horizon.tick?, [], issues⟩

private def lawfulCases : List PackageCase := [
  scenario "1242-LAWFUL-AUCTION-AND-LATER-HANDOVER" "Dieselbe Pfandsache wird öffentlich versteigert, öffentlich angekündigt und am folgenden Tag übereignet. Ein konkretes weiteres Pfandrecht an der Sache ist belegt."
    (procedureEffects sale healthyReview ordinary ++ lawfulAcquisitionRules sale healthyReview ordinary handed [juniorPledge]),
  scenario "1242-PLEDGEE-IS-SUCCESSFUL-BIDDER" "Bei dem ordnungsgemäß durchgeführten Termin erhält der Pfandgläubiger selbst den Zuschlag. Der gesonderte Übergabebefund ist belegt."
    (lawfulAcquisitionRules { sale with buyer := creditor } healthyReview ordinary { handed with purchaser := creditor } [juniorPledge]),
  scenario "1242-AWARD-ALONE-HANDOVER-UNKNOWN" "Öffentliche Versteigerung und Zuschlag sind belegt. Ob die Pfandsache für das dingliche Geschäft bereits übergeben wurde, bleibt offen."
    (lawfulAcquisitionRules sale healthyReview ordinary { handed with handedOver := .unknown } [juniorPledge]),
  scenario "1242-USUFRUCT-OUTRANKS-ALL-PLEDGES" "Der Nießbrauch geht nach vollständiger Rangprüfung sowohl dem verwertenden als auch dem weiteren Pfandrecht vor."
    (lawfulAcquisitionRules sale healthyReview ordinary handed [superiorUse]),
  scenario "1242-USUFRUCT-DOES-NOT-OUTRANK-ONE-PLEDGE" "Ein einzelnes nachgewiesenes vorrangiges Pfandrecht genügt für den festgestellten Nachrang des Nießbrauchs. Die vollständige Liste weiterer Pfandrechte ist dafür unerheblich."
    (lawfulAcquisitionRules sale healthyReview ordinary handed [inferiorUse]),
  scenario "1242-USUFRUCT-PRIORITY-REVIEW-INCOMPLETE" "Der Nießbrauch ist gegenüber dem verwertenden Pfandrecht vorrangig. Weitere betroffene Pfandrechte sind ausdrücklich noch nicht vollständig erfasst."
    (lawfulAcquisitionRules sale healthyReview ordinary handed [openUse])]

private def defectCases : List PackageCase := [
  scenario "1243-SECURED-CLAIM-NOT-DUE-AT-AUCTION" "Das Pfandrecht ist belegt. Die gesicherte Forderung wird erst nach dem tatsächlichen Verkauf fällig."
    (procedureEffects { sale with record := { sale.record with authority := insufficient } } healthyReview ordinary),
  scenario "1243-TOO-MANY-COLLECTIVELY-PLEDGED-OBJECTS" "Für dieselbe Forderung werden zwei eindeutig gemeinsam haftende Pfänder aufgebracht, obwohl nach den Sachverhaltsbelegen eines genügt."
    (procedureEffects sale { healthyReview with number := .selected tooMany } ordinary),
  scenario "1243-UNQUALIFIED-PRIVATE-SALE" "Die nachgewiesene Veräußerung findet aus freier Hand ohne gesetzlich vorgesehene Verkaufsform oder wirksame Änderung statt."
    (procedureEffects nonPublic healthyReview ordinary ++ goodFaithRules nonPublic healthyReview ordinary (appliedTransfer nonPublic .no)),
  scenario "1243-PUBLICITY-MISSING-DESPITE-PERSONAL-NOTICE" "Der Eigentümer wurde persönlich informiert. Eine öffentliche Bekanntmachung des Termins ist nach der Akte ausgeschlossen."
    (OrdinaryPledgeSaleProcedure.personalAuctionNoticeRules (contextAt sale.record publicAuction.opened) publicAuction.plan correctNoticeOfIndividual ++
      procedureEffects sale badPublicity ordinary ++ lawfulAcquisitionRules sale badPublicity ordinary handed [juniorPledge]),
  scenario "1243-PUBLICITY-INCOMPLETE-RECORD" "Zum öffentlichen Aushang dieses Termins fehlt ein Beleg. Seine Unterlassung ist ebenfalls nicht festgestellt."
    (procedureEffects sale { healthyReview with publicity := .unknown } ordinary),
  scenario "1243-UNDERVALUED-GOLD-AWARD" "Im Übrigen öffentlich versteigert. Der tatsächliche Zuschlag für die Goldsache bleibt unter dem konkret belegten Metallwert."
    (procedureEffects sale { healthyReview with metalKind := .valued lowMetal } ordinary),
  scenario "1243-OTHER-CULPABLE-BREACH-AND-LAWFUL-ACQUISITION" "Die Kaufpreisbestimmung verletzt § 1238 Abs. 1. Verschulden und verursachter Schaden des geschützten Eigentümers sind belegt, die Veräußerung erfüllt die Voraussetzungen nach § 1243 Abs. 1."
    (damagesRules sale ordinary loss ++ lawfulAcquisitionRules sale healthyReview ordinary handed),
  scenario "1243-NO-FAULT-FOR-OTHER-BREACH" "Die abweichenden Kaufpreisbedingungen stehen fest. Ein Verschulden des Pfandgläubigers ist ausdrücklich ausgeschlossen."
    (damagesRules sale ordinary { loss with faultOfThisPledgeeForThisBreach := .no }),
  scenario "1243-CAUSATION-OPEN-DESPITE-CULPABLE-BREACH" "Ein schuldhafter Verstoß gegen die Kaufpreisbedingungen ist belegt, seine Ursächlichkeit für einen Schaden bleibt offen."
    (damagesRules sale ordinary { loss with causedDamage := .unknown }),
  scenario "1243-INDIVIDUAL-NOTICE-OMITTED-BUT-VALIDLY-WAIVED" "Die besondere Benachrichtigung bleibt aufgrund einer wirksamen Vereinbarung für diese Veräußerung aus. Der geprüfte Ersatzanspruch setzt das Bestehen genau dieser Pflicht voraus."
    (agreementRules sale separateNoticeVariation ++ damagesRules sale (.agreement separateNoticeVariation) personalNoticeLoss),
  scenario "1243-WAIVER-OF-OTHER-RULE-DOES-NOT-REMOVE-BREACH" "Die persönliche Benachrichtigung ist wirksam abbedungen. Die festgestellte Pflichtverletzung betrifft jedoch die Durchführungsform nach § 1236."
    (damagesRules sale (.agreement separateNoticeVariation) { loss with otherRule := .other sale.record.plan .mode1236 .yes }),
  scenario "1243-EXTERNAL-BREACH-EVIDENCE-FROM-OTHER-SALE" "Der mitgeteilte Verfahrensverstoß betrifft ausschließlich eine andere Veräußerungsakte."
    (damagesRules sale ordinary { loss with otherRule := .other "Fremde Verwertung" .personalNotice1237 .yes })]

private def faithCases : List PackageCase := [
  scenario "1244-PUBLIC-FORM-DEFECTIVE-PUBLICITY-KNOWN-THIRD-RIGHT" "Die öffentliche Versteigerung erfüllt die Verkaufsform, wurde aber entgegen § 1237 Satz 1 nicht öffentlich angekündigt. Der Erwerber kennt dieses Verfahrensdefizit ohne grobe Fahrlässigkeit nicht, kennt aber das bestimmte Pfandrecht des Dritten."
    (procedureEffects sale badPublicity ordinary ++ lawfulAcquisitionRules sale badPublicity ordinary handed [juniorPledge] ++
      goodFaithRules sale badPublicity ordinary (appliedTransfer sale .yes) [thirdRight]),
  scenario "1244-PUBLIC-FORM-DEFECTIVE-PUBLICITY-UNKNOWN-THIRD-RIGHT" "Die ansonsten gleiche Akte enthält eigenständige Gutglaubensbelege für das Drittrecht und den verletzten Verfahrenspunkt."
    (goodFaithRules sale badPublicity ordinary (appliedTransfer sale .no) [thirdRight]),
  scenario "1244-BUYER-KNOWS-LEGALITY-DEFECT" "Der Käufer wusste beim Eigentumserwerb von der fehlenden öffentlichen Bekanntmachung."
    (let f := appliedTransfer sale .no
     goodFaithRules sale badPublicity ordinary { f with goodFaith := { f.goodFaith with lawfulnessDefectKnown := .yes } }),
  scenario "1244-GOOD-FAITH-ONLY-AT-AWARD" "Die Akte belegt Gutgläubigkeit beim Zuschlag. Für die am Folgetag vollzogene Besitzübergabe fehlt ein passender Kenntnisbeleg."
    (let f := appliedTransfer sale .no
     goodFaithRules sale badPublicity ordinary { f with goodFaith := { f.goodFaith with whenExamined := saleAt } }),
  scenario "1244-PUBLIC-SALE-WITHOUT-EXISTING-PLEDGE" "Die Versteigerung entspricht § 1235. Dem als Pfandgläubiger auftretenden Veräußerer steht nachweislich kein Pfandrecht zu."
    (goodFaithRules improperlyPledged { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary (appliedTransfer improperlyPledged .no)),
  scenario "1244-LEGAL-LIEN-EVIDENCE-IS-CONTRADICTORY" "Die Akte belegt ein bestehendes Pfandrecht und behauptet zugleich für dieselbe Person, Sache und Zeit, dass ein Pfandrecht fehlt."
    (let inconsistent := { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge }
     lawfulAcquisitionRules sale inconsistent ordinary handed ++ goodFaithRules sale inconsistent ordinary (appliedTransfer sale .no)),
  scenario "1244-ACTUAL-TITLE-PROCEDURE-NOT-MERE-PAPER" "Trotz materiell fehlenden Pfandrechts war ein Titel gegen den Eigentümer vollstreckbar. Der tatsächliche Verkauf wurde nach diesem Titel und den Vollstreckungsvorschriften durchgeführt."
    (goodFaithRules titleSale { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary (appliedTransfer titleSale .no)),
  scenario "1244-TITLE-EXISTS-BUT-PROCEDURE-NOT-USED" "Der Titel ist vorhanden. Die tatsächliche Durchführung nach dem Titelweg ist ausdrücklich verneint."
    (goodFaithRules { titleSale with method := .enforcement ⟨validTitle, .no⟩ } { healthyReview with sellerPledgeEvidence := some claimantHasNoPledge } ordinary
      (appliedTransfer titleSale .no)),
  scenario "1244-METAL-FREE-HAND-PROCEDURE" "Der frühere bezeichnete Termin endete ohne genügendes Gebot. Die befugte Versteigerungsperson veräußert aus freier Hand zum aktuell belegten Metallwert."
    (goodFaithRules metalSale healthyReview ordinary (appliedTransfer metalSale .no)),
  scenario "1244-CONSTITUTUM-LATER-PHYSICAL-POSSESSION" "Bei dem fehlerhaften Verkauf wurde Besitzmittlung vereinbart. Der für den entsprechenden Gutglaubenserwerb maßgebliche spätere Besitzübergang ist gesondert belegt."
    (goodFaithRules sale badPublicity ordinary usingConstitutum),
  scenario "1244-ASSIGNMENT-WITH-INDIRECT-POSSESSION" "Der Verkäufer tritt den Herausgabeanspruch ab und war zu diesem Zeitpunkt mittelbarer Besitzer. Der Kenntnisbeleg gilt genau bei Abtretung."
    (goodFaithRules sale badPublicity ordinary (usingAssignment .yes)),
  scenario "1244-ASSIGNMENT-NEEDS-THIRD-PARTY-DELIVERY" "Der Verkäufer war bei Abtretung kein mittelbarer Besitzer. Der Käufer erhält Besitz später vom bezeichneten Dritten."
    (goodFaithRules sale badPublicity ordinary (usingAssignment .no))]

private def variationCases : List PackageCase := [
  scenario "1245-AFTER-AUTHORITY-WITH-AFFECTED-RIGHT-CONSENT" "Der maßgebliche Eigentümer und Pfandgläubiger vereinbaren nach Eintritt der Verkaufsberechtigung die konkrete Abweichung bei der öffentlichen Bekanntmachung. Der betroffene Rechtsinhaber erklärt die Zustimmung gegenüber dem Begünstigten."
    (agreementRules sale certifiedAgreement ++ lawfulAcquisitionRules sale badPublicity (.agreement certifiedAgreement) handed),
  scenario "1245-AFFECTED-RIGHTS-CONSENT-OPEN" "Für das erlöschende Recht fehlt der Zustimmungsbeleg. Die Zustimmung ist auch nicht ausdrücklich verneint."
    (agreementRules sale { certifiedAgreement with relevantRights := [{ affected with consent := none }] }),
  scenario "1245-AFFECTED-RIGHT-CONSENT-MISADDRESSED" "Der Rechtsinhaber erklärt sein Einverständnis allein gegenüber einer anderen Person als dem rechtlich Begünstigten."
    (agreementRules sale { certifiedAgreement with relevantRights := [{ affected with consent := some { consent with recipient := formerOwner } }] }),
  scenario "1245-WAIVER-BEFORE-SALE-AUTHORITY" "Der Verzicht auf die vorgeschriebene Bekanntmachung wird vor Fälligkeit und vor Eintritt der Verkaufsberechtigung vereinbart."
    (agreementRules sale tooEarly ++ procedureEffects sale badPublicity (.agreement tooEarly)),
  scenario "1246-EQUITABLE-REQUEST-AND-EFFECTIVE-COURT-ORDER" "Ein Beteiligter verlangt die nach billigem Ermessen passende alternative Methode. Eine Einigung kommt nicht zustande, und ein einschlägiger Gerichtsbeschluss wird vor der Veräußerung wirksam."
    (equitableMethodRules nonPublic request ++ lawfulAcquisitionRules nonPublic healthyReview (.courtDecision request) handed),
  scenario "1246-COURT-COMPETENCE-WITHOUT-MERITS-OR-ORDER" "Ausbleibende Einigung und berechtigter Antragsteller stehen fest. Die Billigkeit der konkreten Methode und die gerichtliche Entscheidung sind offen."
    (equitableMethodRules nonPublic { request with equitableInInterestsOfParticipants := .unknown, courtOrder := none })]

def package : Package :=
  ⟨"ordinary-pledge-sale-effects", "Rechtmäßigkeit, Gutglaubenserwerb und Wirkungen der Pfandverwertung nach §§ 1242–1246 BGB",
    lawfulCases ++ defectCases ++ faithCases ++ variationCases⟩

end GermanLegalLean.BGB.OrdinaryPledgeSaleEffects
