import GermanLegalLean.Statutes.BGB.PledgeEnding
import GermanLegalLean.Statutes.BGB.OrdinaryPledgeSaleAuthority

namespace GermanLegalLean.BGB.CommercialPledgeEnforcement

open AvoidanceGrounds (Moment Observation)
open PledgeIncidentsAndCare (PledgeKey PledgeAt)
open MortgageEstablishmentAndScope (Money)
open OrdinaryPledgeSaleAuthority (SaleAuthority ForfeitureClause)

abbrev privateSaleSource := "bgb.1259.1.private-sale-at-current-price-under-commercial-pledge-agreement"
abbrev appropriationSource := "bgb.1259.1.agreed-transfer-of-title-on-maturity-under-commercial-pledge"
abbrev creditSource := "bgb.1259.2.owner-credited-with-market-price-on-due-date"
abbrev exclusion1229Source := "bgb.1259.3.section-1229-inapplicable-within-commercial-pledge-exception"
abbrev exclusionProcedureSource := "bgb.1259.3.sections-1233-to-1239-inapplicable-within-commercial-pledge-exception"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def compareAt (l r : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match l, r with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def bound (identified : Bool) (label : String) (refs : List String) : Guard :=
  if identified then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

inductive PartyClass where
  | entrepreneur | publicLegalPerson | publicSpecialAssets | noneOfThese | unknown | disputed
  deriving Repr

structure PartyAtAgreement where
  pledge : PledgeKey
  person : String
  atTime : Observation
  category : PartyClass
  exactRoleHeldAtAgreement : Evidence := .unknown
  legallyClassifiedForThisTransaction : Evidence := .unknown
  deriving Repr

def PartyAtAgreement.qualifies (p : PartyAtAgreement) (key : PledgeKey) (person role : String)
    (time : Observation) (refs : List String) : Guard := .all [
  bound (p.pledge == key && p.person == person) s!"Statusakte betrifft genau die Partei in der Rolle {role} und dieses Pfand" refs,
  compareAt p.atTime time same s!"Die Stellung als {role} wurde bei der Abrede festgestellt" refs,
  premise s!"Die bezeichnete Person ist bei der konkreten Abrede {role}" p.exactRoleHeldAtAgreement refs,
  premise "Rechtsstellung der Partei bei diesem Geschäft ist rechtlich bestimmt" p.legallyClassifiedForThisTransaction refs,
  match p.category with
  | .entrepreneur | .publicLegalPerson | .publicSpecialAssets => .top
  | .noneOfThese => .bottom
  | .unknown => gap "Unternehmer, juristische Person des öffentlichen Rechts oder öffentlich-rechtliches Sondervermögen" refs
  | .disputed => premise "Gesetzlich erforderliche Eigenschaft der Vertragspartei ist streitig" .disputed refs]

inductive MarketKind where
  | exchange | market | neither | unknown | disputed
  deriving BEq, Repr

structure MarketPosition where
  pledge : PledgeKey
  atTime : Observation
  kind : MarketKind
  rightMarketEstablished : Evidence := .unknown
  deriving Repr

def MarketPosition.qualifies (p : MarketPosition) (key : PledgeKey) (atTime : Observation) (refs : List String) : Guard := .all [
  bound (p.pledge == key) "Preisbeobachtung betrifft die konkrete Pfandsache" refs,
  compareAt p.atTime atTime same "Preisart ist am maßgeblichen Zeitpunkt festgestellt" refs,
  premise "Rechtlich einschlägiger Preisbezug ist für die konkrete Pfandsache beurteilt" p.rightMarketEstablished refs,
  match p.kind with
  | .exchange | .market => .top
  | .neither => .bottom
  | .unknown => gap "Börsen- oder Marktpreis für die bezeichnete Pfandsache" refs
  | .disputed => premise "Börsen- oder Marktpreis ist für diese Pfandsache streitig" .disputed refs]

inductive AgreedRoute where
  | privateSale (expresslyAtCurrentPrice : Evidence)
  | accessionAtMaturity (titleAccrualRatherThanPromise : Evidence)
  | anotherRoute | unknown | disputed
  deriving Repr

inductive AgreementMoment where
  | atPledge (madeInThisSamePledgeTransaction : Evidence)
  | separatelyReviewed (legalApplicationOfSection1259ToThisOtherTime : Evidence)
  | unknown | disputed
  deriving Repr

structure Agreement where
  pledge : PledgeKey
  claim : String
  id : String
  owner : String
  creditor : String
  concluded : Observation
  timing : AgreementMoment
  ownerFile : PartyAtAgreement
  creditorFile : PartyAtAgreement
  market : MarketPosition
  route : AgreedRoute
  agreedByBothForThisPledge : Evidence := .unknown
  deriving Repr

structure Case where
  security : PledgeAt
  agreement : Agreement
  deriving Repr

def Case.asOf (c : Case) := c.security.pledge.context.asOf

def Case.claim (c : Case) := c.security.pledge.claim.id

private def Case.samePledgeOrigin (c : Case) (authority : SaleAuthority) (refs : List String) : Guard :=
  match c.security.pledge.completed, authority.security.pledge.completed with
  | .occurred identified, .occurred reviewed =>
    if same identified reviewed then .top else
      premise "Bezeichnete Pfandbestellung und Verkaufsakte haben widersprüchliche Entstehungsdaten" .disputed refs
  | .disputed, _ | _, .disputed => premise "Entstehungszeit desselben Pfandrechts ist streitig" .disputed refs
  | _, _ => gap "Dasselbe festgestellte Entstehungsereignis des Pfandrechts ist belegt" refs

def Case.clauseScope (c : Case) (refs : List String) : Guard :=
  let a := c.agreement
  .all [c.security.guard refs,
    bound (a.pledge == c.security.key && a.claim == c.claim && a.creditor == c.security.holder)
      "Verwertungsabrede betrifft dasselbe Pfand, dieselbe Forderung und denselben Pfandgläubiger" refs,
    .check "Abrede, Eigentümer und Pfandgläubiger sind bestimmt" (!a.id.isEmpty && !a.owner.isEmpty && !a.creditor.isEmpty && a.owner != a.creditor),
    a.concluded.seen c.asOf "Festgestellter Abschluss der Verwertungsabrede" refs,
    premise "Genau diese Parteien haben die bezeichnete Verwertungsabrede für dieses Pfand geschlossen" a.agreedByBothForThisPledge refs,
    a.ownerFile.qualifies a.pledge a.owner "Eigentümer" a.concluded refs,
    a.creditorFile.qualifies a.pledge a.creditor "Pfandgläubiger" a.concluded refs,
    a.market.qualifies a.pledge a.concluded refs,
    match a.timing with
    | .atPledge matched => .all [
        compareAt a.concluded c.security.pledge.completed Moment.noLaterThan "Die Abrede ist spätestens bei Abschluss der Verpfändung getroffen" refs,
        premise "Abrede gehört rechtlich zu demselben konkreten Verpfändungsvorgang" matched refs]
    | .separatelyReviewed legal =>
      premise "Anwendbarkeit der Sonderregel bei einem anderen Abschlusszeitpunkt ist für diese Abrede rechtlich geprüft" legal refs
    | .unknown => gap "Rechtlich erheblicher Bezug des Abschlusszeitpunkts zur Verpfändung" refs
    | .disputed => premise "Zeitliche Einordnung der Verwertungsabrede ist streitig" .disputed refs]

def Case.privateSaleTerms (c : Case) : Guard := .all [c.clauseScope [privateSaleSource],
  match c.agreement.route with
  | .privateSale currentPrice => premise "Abrede erlaubt Verkauf aus freier Hand zum laufenden Preis" currentPrice [privateSaleSource]
  | .unknown => gap "Konkrete abweichende Verwertungsart und ihre Voraussetzungen" [privateSaleSource]
  | .disputed => premise "Verwertungsart der Abrede ist streitig" .disputed [privateSaleSource]
  | _ => .bottom]

def Case.appropriationTerms (c : Case) : Guard := .all [c.clauseScope [appropriationSource],
  match c.agreement.route with
  | .accessionAtMaturity titleEffect => premise "Abrede sieht dinglichen Eigentumszufall bei Fälligkeit vor" titleEffect [appropriationSource]
  | .unknown => gap "Konkrete abweichende Verwertungsart und ihre Voraussetzungen" [appropriationSource]
  | .disputed => premise "Verwertungsart der Abrede ist streitig" .disputed [appropriationSource]
  | _ => .bottom]

structure DueClaim where
  pledge : PledgeKey
  clause : String
  claim : String
  holder : String
  due : Observation
  becomesDueUnderThisAgreement : Evidence := .unknown
  sameSecurityAndHolderAtDue : Evidence := .unknown
  otherwiseOutstandingAtDue : Evidence := .unknown
  outstanding : Option Money := none
  deriving Repr

def DueClaim.qualifies (d : DueClaim) (c : Case) (refs : List String) : Guard := .all [
  bound (d.pledge == c.security.key && d.clause == c.agreement.id && d.claim == c.claim && d.holder == c.agreement.creditor)
    "Fälligkeitsprüfung betrifft dieselbe Verwertungsabrede, Pfandposition und Forderung" refs,
  d.due.seen c.asOf "Festgestellter rechtlich maßgeblicher Eintritt der Fälligkeit" refs,
  compareAt c.security.pledge.completed d.due Moment.noLaterThan "Die Fälligkeit betrifft das bereits bestellte Pfand" refs,
  compareAt c.agreement.concluded d.due Moment.noLaterThan "Die konkrete Abrede liegt bei der Fälligkeit bereits vor" refs,
  premise "Ein für den Eigentumszufall oder die Preisbewertung rechtlich maßgeblicher Fälligkeitseintritt ist für diese Abrede festgestellt"
    d.becomesDueUnderThisAgreement refs,
  premise "Das Pfand steht bei der Fälligkeit genau diesem Pfandgläubiger für die bezeichnete Forderung zu" d.sameSecurityAndHolderAtDue refs,
  match d.otherwiseOutstandingAtDue, d.outstanding with
  | .yes, some amount =>
    if amount.units == 0 then
      premise "Forderung wird unmittelbar vor der Verwertung zugleich als offen und als mit einer Restschuld von null beziffert" .disputed refs
    else premise "Die konkret bezifferte Forderung ist noch unbefriedigt" .yes refs
  | .no, some amount =>
    if 0 < amount.units then
      premise "Gesicherte Forderung wird zugleich als befriedigt und mit einem positiven Rest beziffert" .disputed refs
    else premise "Forderung ist unmittelbar vor der Anwendung dieser Sonderregel noch unbefriedigt" .no refs
  | evidence, _ => premise "Forderung ist unmittelbar vor der Anwendung dieser Sonderregel noch unbefriedigt" evidence refs]

def Case.acquisitionOnMaturity (c : Case) (d : DueClaim) : Guard := .all [c.appropriationTerms, d.qualifies c [appropriationSource]]

inductive SaleActor where
  | creditor (who : String)
  | thirdPerson (who : String) (actsOnBehalfOfCreditorForThisSale : Evidence)
  | unknown | disputed
  deriving Repr

structure PriceQuote where
  pledge : PledgeKey
  clause : String
  atTime : Observation
  market : MarketKind
  quote : Money
  marketPriceAtThatTime : Evidence := .unknown
  deriving Repr

def PriceQuote.qualifies (q : PriceQuote) (c : Case) (date : Observation)
    (comparison : Moment → Moment → Bool) (refs : List String) : Guard := .all [
  bound (q.pledge == c.security.key && q.clause == c.agreement.id)
    "Kursakte betrifft dieselbe Pfandsache und dieselbe Verwertungsabrede" refs,
  q.atTime.seen c.asOf "Tatsächlich festgestellte Kurs- oder Preiszeit" refs,
  compareAt q.atTime date comparison "Kurszeit entspricht dem für diese Rechtsfolge maßgeblichen Bewertungszeitpunkt" refs,
  .check "Werteinheit des festgestellten Preises ist bezeichnet" !q.quote.currencyUnit.isEmpty,
  premise "Kurs entspricht dem rechtlich maßgeblichen Preis genau dieser Sache zum einschlägigen Zeitpunkt" q.marketPriceAtThatTime refs,
  match q.market with
  | .exchange | .market => .top
  | .neither => .bottom
  | .unknown => gap "Börsen- oder Marktpreis für diese Preisfeststellung" refs
  | .disputed => premise "Preisart ist streitig" .disputed refs]

structure PrivateSale where
  pledge : PledgeKey
  clause : String
  operation : String
  occurs : Observation
  actor : SaleActor
  kindCompliesWithAgreedPrivateSale : Evidence := .unknown
  achievedPrice : Money
  currentQuote : PriceQuote
  authority : SaleAuthority
  deriving Repr

def Case.matchedPrivateSale (c : Case) (s : PrivateSale) : Guard :=
  let refs := [privateSaleSource, OrdinaryPledgeSaleAuthority.maturitySource, OrdinaryPledgeSaleAuthority.monetarySource]
  .all [c.privateSaleTerms,
    bound (s.pledge == c.security.key && s.clause == c.agreement.id && s.authority.security.key == c.security.key &&
      s.authority.claim == c.claim && s.authority.security.holder == c.agreement.creditor)
      "Verkauf und Verkaufsbefugnis sind derselben konkreten Abrede, Pfandsache, Forderung und demselben Pfandgläubiger zugeordnet" refs,
    c.samePledgeOrigin s.authority refs,
    compareAt s.authority.security.atTime s.occurs same "Beurteilung der konkreten Verkaufsberechtigung am Verkaufstag und -zeitpunkt" refs,
    s.authority.guard,
    s.occurs.seen c.asOf "Festgestellte Durchführung des Verkaufs" refs,
    compareAt c.agreement.concluded s.occurs Moment.noLaterThan "Verwertungsabrede liegt bei der Durchführung bereits vor" refs,
    .check "Konkretes Verkaufsgeschäft ist bezeichnet" !s.operation.isEmpty,
    premise "Das konkrete Geschäft erfolgt in der vereinbarten Form des Verkaufs aus freier Hand" s.kindCompliesWithAgreedPrivateSale refs,
    (match s.actor with
    | .creditor who => .check "Der konkret berechtigte Pfandgläubiger verkauft selbst" (who == c.agreement.creditor)
    | .thirdPerson who mandated => .all [.check "Ein vom Pfandgläubiger verschiedener Verkäufer ist bezeichnet"
        (!who.isEmpty && who != c.agreement.creditor), premise "Dritter setzt die Pfandverwertung rechtlich zugeordnet um" mandated refs]
    | .unknown => gap "Der Pfandgläubiger selbst oder ein von ihm eingesetzter Dritter verkauft" refs
    | .disputed => premise "Zur Verwertung eingesetzte Person ist streitig" .disputed refs),
    s.currentQuote.qualifies c s.occurs same refs,
    .check "Vereinbarter Kaufpreis entspricht dem belegten laufenden Preis in derselben Einheit"
      (s.achievedPrice.currencyUnit == s.currentQuote.quote.currencyUnit && s.achievedPrice.units == s.currentQuote.quote.units)]

inductive Settlement where
  | appropriation (maturity : DueClaim)
  | privateSale (sale : PrivateSale) (maturity : DueClaim) (sentenceTwoAppliesToThisSale : Evidence)
  deriving Repr

def Settlement.maturity : Settlement → DueClaim
  | .appropriation due | .privateSale _ due _ => due

def Settlement.qualified (s : Settlement) (c : Case) : Guard :=
  match s with
  | .appropriation due => c.acquisitionOnMaturity due
  | .privateSale sale due legal => .all [c.matchedPrivateSale sale, due.qualifies c [creditSource],
      compareAt due.due sale.occurs Moment.noLaterThan "Der nach Satz 2 geprüfte Fälligkeitstermin liegt beim Verkauf bereits vor" [creditSource],
      premise "Die Fiktion des Satzes 2 ist für den konkret bezeichneten Freihandverkauf rechtlich als anwendbar beurteilt" legal [creditSource]]

def Case.creditGuard (c : Case) (s : Settlement) (q : PriceQuote) : Guard := .all [s.qualified c,
  q.qualifies c s.maturity.due (fun price due => compare price.day due.day == .eq) [creditSource],
  match s.maturity.outstanding with
  | some debt => if debt.currencyUnit == q.quote.currencyUnit then .top else
      gap "Preis und offene Forderung sind in derselben rechtlich bestimmten Einheit beziffert" [creditSource]
  | none => gap "Umfang der bei Fälligkeit noch offenen Forderung" [creditSource]]

def Case.creditAmount (c : Case) (s : Settlement) (q : PriceQuote) : Option Money := do
  if !(c.creditGuard s q).established then none else
    let debt ← s.maturity.outstanding
    return ⟨min debt.units q.quote.units, debt.currencyUnit⟩

theorem Case.creditAmount_has_qualified_basis_and_respects_both_limits
    (c : Case) (s : Settlement) (q : PriceQuote) (result : Money)
    (calculated : c.creditAmount s q = some result) :
    ∃ debt, s.maturity.outstanding = some debt ∧ (c.creditGuard s q).Holds true ∧
      result.units ≤ debt.units ∧ result.units ≤ q.quote.units := by
  cases status : (c.creditGuard s q).established with
  | false => simp [Case.creditAmount, status] at calculated
  | true =>
    have justified := (Guard.established_iff _ _).mp status
    cases record : s.maturity.outstanding with
    | none => simp [Case.creditAmount, status, record] at calculated
    | some debt =>
      have amount : (⟨min debt.units q.quote.units, debt.currencyUnit⟩ : Money) = result := by
        simpa [Case.creditAmount, status, record] using calculated
      subst result
      exact ⟨debt, rfl, justified, Nat.min_le_left _ _, Nat.min_le_right _ _⟩

structure OrdinaryRuleAt where
  pledge : PledgeKey
  claim : String
  clause : String
  sectionNumber : Nat
  issue : String
  deriving Repr

def Case.excludes (c : Case) (r : OrdinaryRuleAt) : Guard :=
  let refs := [exclusion1229Source, exclusionProcedureSource]
  .all [bound (r.pledge == c.security.key && r.claim == c.claim && r.clause == c.agreement.id)
      "Vorrangprüfung betrifft diese Abrede und dieselbe Verwertungsfrage" refs,
    .check "Die geprüfte Frage ist bezeichnet" !r.issue.isEmpty,
    .check "Ausdrücklich ausgenommene Vorschrift ist § 1229 oder § 1233 bis § 1239"
      (r.sectionNumber == 1229 || (1233 ≤ r.sectionNumber && r.sectionNumber ≤ 1239)),
    .any [c.privateSaleTerms, c.appropriationTerms]]

def procedureFinding (c : Case) (r : OrdinaryRuleAt) : Branch String :=
  emit "1259-displaces-the-identified-ordinary-pledge-rule"
    (if r.sectionNumber == 1229 then [exclusion1229Source] else [exclusionProcedureSource]) r.issue
    s!"§ {r.sectionNumber} ist im bezeichneten Umfang der geprüften Verwertungsabrede unanwendbar." (c.excludes r) (tick c.agreement.concluded)

def actualForfeitureDisplacement (c : Case) (ordinary : SaleAuthority) (clause : ForfeitureClause) : Branch String :=
  let refs := [exclusion1229Source, OrdinaryPledgeSaleAuthority.forfeitureSource]
  let raw := OrdinaryPledgeSaleAuthority.forfeitureRule ordinary clause
  let r : OrdinaryRuleAt := ⟨clause.pledge, ordinary.claim, clause.id, 1229, clause.id⟩
  let applicable := .all [c.excludes r, c.appropriationTerms,
    bound (clause.beneficiary == c.agreement.creditor && ordinary.security.holder == c.agreement.creditor)
      "Verfallprüfung und Eigentumszufall betreffen denselben Begünstigten und dieselbe Pfandposition" refs,
    c.samePledgeOrigin ordinary refs,
    (match clause.ownershipEffect with
    | .ownershipAccrues => .top
    | .ownershipMustBeConveyed | .anotherEffect => .bottom
    | .unknown => gap "Beide Prüfungen betreffen denselben vereinbarten Eigentumszufall" refs
    | .disputed => premise "Wirkungsart der Abrede ist streitig" .disputed refs),
    compareAt clause.concluded c.agreement.concluded same "Dieselbe Abrede wird zu demselben Abschlusszeitpunkt beurteilt" refs,
    raw.guard]
  emit "1259-displaces-ordinary-voidness-of-this-early-forfeiture-clause" refs clause.id
    "Die sonst aus § 1229 gestützte Nichtigkeit wird im geprüften Ausschnitt der Sonderregel wegen § 1259 Satz 3 verdrängt."
    applicable (tick c.agreement.concluded)

def agreementFindings (c : Case) : List (Branch String) := [
  emit "1259-private-sale-agreement-permitted-at-current-price" [privateSaleSource] c.agreement.id
    "Die Parteien dürfen für dieses Pfand den Freihandverkauf zum laufenden Preis durch den Pfandgläubiger oder einen Dritten vereinbaren."
    c.privateSaleTerms (tick c.agreement.concluded),
  emit "1259-title-accrual-agreement-permitted-at-maturity" [appropriationSource] c.agreement.id
    "Die Parteien dürfen für dieses Pfand den bezeichneten Eigentumszufall bei Fälligkeit vereinbaren." c.appropriationTerms (tick c.agreement.concluded)]

def transferFinding (c : Case) (d : DueClaim) : Branch String :=
  emit "1259-ownership-accrues-on-established-maturity" [appropriationSource] c.security.key.id
    "Bei der festgestellten Fälligkeit fällt dem konkret bezeichneten Pfandgläubiger Eigentum an dieser Pfandsache zu."
    (c.acquisitionOnMaturity d) (tick d.due)

def saleFinding (c : Case) (s : PrivateSale) : Branch String :=
  emit "1259-actual-private-sale-at-attested-current-price" [privateSaleSource] s.operation
    "Der konkrete Freihandverkauf ist von der geprüften Abrede erfasst und entspricht dem festgestellten laufenden Preis."
    (c.matchedPrivateSale s) (tick s.occurs)

def creditFinding (c : Case) (s : Settlement) (q : PriceQuote) : Branch String :=
  let result := match c.creditAmount s q with
    | some m => s!"Die Forderung gilt gemäß § 1259 Satz 2 im gedeckten Umfang von {m.units} {m.currencyUnit} als vom Eigentümer berichtigt."
    | none => "Voraussetzungen und Höhe einer arithmetischen Anrechnung nach § 1259 Satz 2 sind zu prüfen."
  let event := match s with | .appropriation due => due.due | .privateSale sale .. => sale.occurs
  emit "1259-secured-claim-credited-at-due-date-market-price" [creditSource] c.claim result (c.creditGuard s q) (tick event)

namespace Examples

open PledgeEnding.Examples (date atDate assessPledge activationFor)

def stock : MovablesTitle.Object := ⟨⟨"Verwahrter Goldbarren G45", .movable⟩, none⟩
def security : PledgeAt := assessPledge "Pfand G45" stock (atDate 2 1)
def agreedAt := security.pledge.completed
def owner := security.pledge.context.pledgor
def creditor := security.holder
def debt := security.pledge.claim.id
def convention := "Abrede G45 vom 2. Januar"

def parties (person : String) (category : PartyClass) : PartyAtAgreement :=
  ⟨security.key, person, agreedAt, category, .yes, .yes⟩

def appropriation : Case :=
  ⟨security, ⟨security.key, debt, convention, owner, creditor, agreedAt, .atPledge .yes,
    parties owner .entrepreneur, parties creditor .publicLegalPerson, ⟨security.key, agreedAt, .exchange, .yes⟩,
    .accessionAtMaturity .yes, .yes⟩⟩

def saleCase : Case := {appropriation with agreement := {appropriation.agreement with route := .privateSale .yes}}

def due : DueClaim :=
  ⟨security.key, convention, debt, creditor, atDate 4 15, .yes, .yes, .yes, some ⟨93000, "Cent"⟩⟩

def quoteAtDue : PriceQuote := ⟨security.key, convention, due.due, .exchange, ⟨79000, "Cent"⟩, .yes⟩

def actualAuthority : SaleAuthority :=
  let atSale := {security with atTime := atDate 5 3}
  ⟨atSale, activationFor atSale, .originallyForMoney .yes, ⟨debt, debt, .full, ⟨93000, "Cent"⟩, due.due, .yes⟩⟩

def sale : PrivateSale :=
  let s := actualAuthority.security.atTime
  let value : Money := ⟨81500, "Cent"⟩
  ⟨security.key, convention, "Privatverkauf G45", s, .thirdPerson "Beauftragter Edelmetallhändler" .yes,
    .yes, value, ⟨security.key, convention, s, .exchange, value, .yes⟩, actualAuthority⟩

def ordinaryCandidate : ForfeitureClause :=
  ⟨security.key, convention, creditor, agreedAt, .pledgeCreditorAtAgreement .yes, .yes, .ownershipAccrues,
    .beforeAuthorityProvedIndependently .yes⟩

def ordinaryRule (sectionNumber : Nat) : OrdinaryRuleAt :=
  ⟨security.key, debt, convention, sectionNumber, s!"Verwertung des Pfands G45 nach § {sectionNumber}"⟩

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem both_qualified_parties_and_price_type_are_material_to_agreement :
    let c := appropriation
    let privateOwner := {c with agreement := {c.agreement with ownerFile := {c.agreement.ownerFile with category := .noneOfThese}}}
    let noSupportedMarket := {c with agreement := {c.agreement with market := {c.agreement.market with kind := .neither}}}
    let noEvidenceOfOtherParty := {c with agreement := {c.agreement with creditorFile :=
      {c.agreement.creditorFile with legallyClassifiedForThisTransaction := .unknown}}}
    c.appropriationTerms.established = true ∧ saleCase.privateSaleTerms.established = true ∧
    privateOwner.appropriationTerms.established false = true ∧ noSupportedMarket.appropriationTerms.established false = true ∧
    openGuard noEvidenceOfOtherParty.appropriationTerms := by decide

theorem private_sale_requires_qualifying_execution_at_the_running_price :
    let wrongPrice := {sale with achievedPrice := ⟨81000, "Cent"⟩}
    let actorOpen := {sale with actor := .thirdPerson "Beauftragter Edelmetallhändler" .unknown}
    let onItsOwn := {sale with actor := .creditor creditor}
    let noMaturity := {sale with authority := {actualAuthority with maturity := {actualAuthority.maturity with extent := .notDue}}}
    (saleFinding saleCase sale).supported = true ∧ (saleFinding saleCase onItsOwn).supported = true ∧
    (saleFinding saleCase wrongPrice).guard.established false = true ∧ openGuard (saleFinding saleCase actorOpen).guard ∧
    (saleFinding saleCase noMaturity).guard.established false = true := by decide

theorem transfer_and_debt_credit_separate_due_event_and_due_date_price :
    let noDue := {due with due := .unknown}
    let quoteLater := {quoteAtDue with atTime := atDate 4 16}
    let sameDay := {quoteAtDue with atTime := .occurred {date 4 15 with second := 31}}
    let larger := {quoteAtDue with quote := ⟨112000, "Cent"⟩}
    (transferFinding appropriation due).eventAt = tick due.due ∧
    openGuard (transferFinding appropriation noDue).guard ∧
    (appropriation.creditAmount (.appropriation due) sameDay).map Money.units = some 79000 ∧
    (appropriation.creditAmount (.appropriation due) larger).map Money.units = some 93000 ∧
    (creditFinding appropriation (.appropriation due) quoteLater).guard.established false = true ∧
    openGuard (creditFinding saleCase (.privateSale sale due .unknown) quoteAtDue).guard := by decide

theorem quantified_zero_disputes_positive_outstanding_but_unpriced_claim_stays_possible :
    let zero := {due with outstanding := some ⟨0, "Cent"⟩}
    let unpriced := {due with outstanding := none}
    let inconsistentNegative := {due with otherwiseOutstandingAtDue := .no}
    openGuard (transferFinding appropriation zero).guard ∧
    openGuard (creditFinding appropriation (.appropriation zero) quoteAtDue).guard ∧
    (appropriation.creditAmount (.appropriation zero) quoteAtDue).isNone = true ∧
    (transferFinding appropriation unpriced).supported = true ∧
    openGuard (creditFinding appropriation (.appropriation unpriced) quoteAtDue).guard ∧
    openGuard (transferFinding appropriation inconsistentNegative).guard := by decide

theorem exclusion_reaches_only_the_identified_rule_and_scope :
    let foreign := {ordinaryRule 1229 with clause := "Andere Abrede"}
    let legalRange := [1229, 1233, 1234, 1235, 1236, 1237, 1238, 1239]
    (OrdinaryPledgeSaleAuthority.forfeitureRule actualAuthority ordinaryCandidate).supported = true ∧
    (actualForfeitureDisplacement appropriation actualAuthority ordinaryCandidate).supported = true ∧
    (actualForfeitureDisplacement appropriation actualAuthority
      {ordinaryCandidate with ownershipEffect := .ownershipMustBeConveyed}).guard.established false = true ∧
    legalRange.all (fun n => (appropriation.excludes (ordinaryRule n)).established) = true ∧
    (appropriation.excludes (ordinaryRule 1240)).established false = true ∧
    openGuard (appropriation.excludes foreign) := by decide

private def demo (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"CP-" ++ id, description, findings, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1259-COMMERCIAL-APPROPRIATION-CLAUSE"
    "Unternehmer und juristische Person des öffentlichen Rechts schließen die Abrede bei Bestellung des Pfands an einem Goldbarren mit festgestelltem Börsenpreis. Die genau bezeichnete Forderung wird am 15. April fällig."
    (agreementFindings appropriation ++ [transferFinding appropriation due, creditFinding appropriation (.appropriation due) quoteAtDue]),
  demo "1259-REVIEWED-THIRD-PARTY-SALE"
    "Beide Parteien haben bei der Pfandbestellung den Freihandverkauf zum laufenden Preis vereinbart. Der beauftragte Dritte verkauft im Mai zum für genau diesen Zeitpunkt festgestellten Preis."
    (agreementFindings saleCase ++ [saleFinding saleCase sale]),
  demo "1259-DISPUTABLE-CASE-OF-PRIVATE-SALE-CREDIT"
    "Der konkrete Freihandverkauf zum laufenden Preis ist belegt. Ob Satz 2 in diesem Fall des Verkaufs unmittelbar eingreift, ist offen."
    [saleFinding saleCase sale, creditFinding saleCase (.privateSale sale due .unknown) quoteAtDue],
  demo "1259-WRONG-RUNNING-PRICE"
    "Der konkret vereinbarte Kaufpreis unterschreitet den festgestellten laufenden Preis für genau diesen Verkauf."
    [saleFinding saleCase {sale with achievedPrice := ⟨81000, "Cent"⟩}],
  demo "1259-PARTY-OUTSIDE-LIST"
    "Der Eigentümer gehört bei der konkreten Abrede erwiesenermaßen keiner der drei gesetzlich genannten Gruppen an."
    (agreementFindings {appropriation with agreement := {appropriation.agreement with ownerFile := parties owner .noneOfThese}}),
  demo "1259-CREDITOR-CLASS-OPEN"
    "Die Stellung der zweiten Vertragspartei bei genau diesem Geschäft ist rechtlich noch nicht eingeordnet."
    (agreementFindings {saleCase with agreement := {saleCase.agreement with creditorFile := parties creditor .unknown}}),
  demo "1259-MATURITY-POINT-OPEN"
    "Die Abrede über den Eigentumszufall ist in ihrem Umfang geprüft. Ob und wann die zugeordnete Forderung fällig geworden ist, ist offen."
    [transferFinding appropriation {due with due := .unknown}],
  demo "1259-EARLIER-VALUE-OF-OTHER-DAY"
    "Eigentum fällt bei der festgestellten Fälligkeit am 15. April zu. Nur der Preis des Vortages ist belegt."
    [transferFinding appropriation due, creditFinding appropriation (.appropriation due) {quoteAtDue with atTime := atDate 4 14}],
  demo "1259-OUTSTANDING-BUT-QUANTIFIED-AS-ZERO"
    "Beim Eintritt der Fälligkeit ist die Forderung zugleich als noch unbefriedigt und mit einer Restschuld von null Cent angegeben. Der Widerspruch bleibt für Eigentumszufall und Anrechnung offen."
    [transferFinding appropriation {due with outstanding := some ⟨0, "Cent"⟩},
      creditFinding appropriation (.appropriation {due with outstanding := some ⟨0, "Cent"⟩}) quoteAtDue],
  demo "1259-OUTSTANDING-WITHOUT-QUANTIFICATION"
    "Die Forderung ist bei Fälligkeit nachweislich noch unbefriedigt. Die Restschuld ist noch nicht beziffert."
    [transferFinding appropriation {due with outstanding := none},
      creditFinding appropriation (.appropriation {due with outstanding := none}) quoteAtDue],
  demo "1259-ORDINARY-SALE-REQUIREMENTS-EXPRESSLY-DISPLACED"
    "Der geprüfte Freihandverkauf wird mit den im Gesetz bezeichneten Vorschriften zur Durchführung verglichen. Die zusätzlich geprüfte Vorschrift § 1240 liegt außerhalb der ausdrücklichen Verdrängung in Satz 3."
    ([1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240].map fun n => procedureFinding saleCase (ordinaryRule n)),
  demo "1259-SAME-CLAUSE-DISPLACES-ORDINARY-VOIDNESS"
    "Bei derselben vor Fälligkeit geschlossenen Abrede würde die allgemeine Vorschrift die Nichtigkeit stützen. Die qualifizierte Sonderabrede verdrängt diese Folge in dem geprüften Ausschnitt."
    [OrdinaryPledgeSaleAuthority.forfeitureRule actualAuthority ordinaryCandidate,
      actualForfeitureDisplacement appropriation actualAuthority ordinaryCandidate],
  demo "1259-NO-DISPLACEMENT-FOR-ANOTHER-CLAUSE"
    "Zur geprüften Abrede liegt ein grundsätzlich einschlägiger Sondertatbestand vor. Die Vergleichsfrage betrifft eine andere Verwertungsabrede."
    [procedureFinding appropriation {ordinaryRule 1229 with clause := "Andere Abrede"}]]

end Examples

def package : Package := ⟨"commercial-pledge-enforcement", "Verwertung des gewerblichen Pfandes § 1259 BGB", Examples.cases⟩

end GermanLegalLean.BGB.CommercialPledgeEnforcement
