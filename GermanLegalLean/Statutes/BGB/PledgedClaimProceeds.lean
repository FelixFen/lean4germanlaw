import GermanLegalLean.Statutes.BGB.PledgedClaimCollectionDuties

namespace GermanLegalLean.BGB.PledgedClaimProceeds

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeKey)
open PledgedClaimCollection (Case Tender CollectionLimit)
open MortgageEstablishmentAndScope (Money)

abbrev titleSource := "bgb.1287.1.creditor-acquires-performed-asset-at-conforming-performance"
abbrev substitutePledgeSource := "bgb.1287.1.pledgee-acquires-substitute-pledge-in-performed-asset"
abbrev landSecuritySource := "bgb.1287.2.security-mortgage-for-land-transferred-in-performance"
abbrev shipSecuritySource := "bgb.1287.2.ship-mortgage-for-registered-vessel-or-vessel-under-construction"
abbrev investSource := "bgb.1288.1.1.bilateral-cooperation-to-invest-jointly-collected-money-as-appropriate-under-section-240a"
abbrev simultaneousSource := "bgb.1288.1.1.pledge-to-be-constituted-simultaneously-with-investment"
abbrev choosesSource := "bgb.1288.1.2.creditor-determines-kind-of-investment"
abbrev creditSource := "bgb.1288.2.1.sole-collection-credits-secured-claim-with-amount-due-for-satisfaction"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def ordered (x y : Observation) (accept : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

inductive PerformedAssetKind where
  | money (paidAmount : Money)
  | movableThing | transferableRight | landTitle | registeredShipTitle | registeredConstructionTitle
  | serviceWithoutAsset | other | unknown | disputed
  deriving Repr

inductive PerformanceRoute where
  | section1281
  | section1282 (limit : Option CollectionLimit)
  | unknown | disputed
  deriving Repr

structure Performance where
  pledge : RightPledgeKey
  id : String
  occurred : Observation
  tender : Tender
  asset : String
  kind : PerformedAssetKind
  route : PerformanceRoute
  identifiableAssetOfTheOwedPerformance : Evidence := .unknown
  legallyPerformedInTheIdentifiedExtent : Evidence := .unknown
  deriving Repr

private def Performance.routeGuard (f : Performance) (c : Case) (refs : List String) : Guard :=
  match f.route with
  | .section1281 => match (PledgedClaimCollection.preTenderRules c f.tender).find?
      (·.id == "1281-particular-performance-has-the-required-joint-recipients") with
    | some row => row.guard
    | none => gap "Nachweis der rechtlich entsprechenden gemeinschaftlichen Leistung nach § 1281" refs
  | .section1282 limit => (PledgedClaimCollection.postTenderRule c f.tender limit).guard
  | .unknown => gap "Rechtlich einschlägiger Leistungsweg nach § 1281 oder § 1282" refs
  | .disputed => premise "Rechtlich einschlägiger Leistungsweg ist streitig" .disputed refs

private def Performance.assetMatchesClaim (f : Performance) (c : Case) (refs : List String) : Guard :=
  let conflict (verified : Evidence) :=
    if verified == .yes || verified == .disputed then
      premise "Einordnung der geschuldeten und der tatsächlich geleisteten Leistung widerspricht sich hinsichtlich Geld- oder Nichtgeldleistung" .disputed refs
    else gap "Rechtlich geprüfte Zuordnung von geschuldetem und geleistetem Gegenstand" refs
  match c.performance, f.kind with
  | .unknown, _ | _, .unknown => gap "Art der geschuldeten und geleisteten Leistung ist im konkreten Umfang festgestellt" refs
  | .disputed, _ | _, .disputed => premise "Art der geschuldeten oder geleisteten Leistung ist streitig" .disputed refs
  | .monetary e, .money _ => premise "Die konkret verpfändete Forderung ist eine Geldforderung" e refs
  | .monetary e, _ | .specificThing _ e, .money _ | .otherService _ e, .money _ => conflict e
  | .specificThing asset e, _ => .all [matched (asset == f.asset)
      "Die geleistete Sache gehört zu genau dem bestimmten geschuldeten Gegenstand" refs,
      premise "Genau diese Sache ist Gegenstand der konkret verpfändeten Forderung" e refs]
  | .otherService _ e, _ => premise "Die tatsächlich bewirkte andere Leistung entspricht der rechtlich bestimmten verpfändeten Forderung" e refs

def Performance.qualifies (f : Performance) (c : Case) (refs : List String) : Guard := .all [c.scope refs,
  matched (f.pledge == c.pledge.key && f.tender.pledge == c.pledge.key && f.tender.id == f.id)
    "Tatsächliche Leistung und beurteiltes Leistungsangebot betreffen genau denselben Vorgang derselben Forderung" refs,
  .check "Die gesamte geprüfte Leistung und zugeordnete Zahlung oder Sache sind bezeichnet" (!f.id.isEmpty && !f.asset.isEmpty),
  f.occurred.seen c.pledge.right.asOf "Festgestellte tatsächliche Leistung des Forderungsschuldners" refs,
  ordered f.occurred f.tender.madeAt same "Tatsächliche Leistung und Empfängerprüfung betreffen dieselbe Zeitmarke" refs,
  f.routeGuard c refs,
  f.assetMatchesClaim c refs,
  premise "Der konkret geleistete Gegenstand ist gerade der geschuldete Gegenstand im geprüften Ausschnitt"
    f.identifiableAssetOfTheOwedPerformance refs,
  premise "Die nach § 1281 oder § 1282 geprüfte Leistung wurde im bezeichneten Umfang rechtlich bewirkt"
    f.legallyPerformedInTheIdentifiedExtent refs,
  match f.kind with
  | .money amount => match f.tender.amount with
    | some tendered => if amount.units == tendered.units && amount.currencyUnit == tendered.currencyUnit && !amount.currencyUnit.isEmpty then .top
      else premise "Geldbetrag im Leistungsbefund und Betrag in der Empfängerprüfung stimmen nicht überein" .disputed refs
    | none => gap "Der konkret geleistete Betrag ist dem geprüften Zahlungsangebot zugeordnet" refs
  | _ => .top]

private def Performance.assetTypes (f : Performance) : Guard × Guard × Guard :=
  match f.kind with
  | .landTitle => (.bottom, .top, .bottom)
  | .registeredShipTitle | .registeredConstructionTitle => (.bottom, .bottom, .top)
  | .money _ | .movableThing | .transferableRight => (.top, .bottom, .bottom)
  | .serviceWithoutAsset => (.bottom, .bottom, .bottom)
  | .unknown | .other =>
    let unchecked := gap "Die konkrete Art des geleisteten Gegenstands ist rechtlich bestimmt" [titleSource]
    (unchecked, unchecked, unchecked)
  | .disputed =>
    let disputed := premise "Art des geleisteten Gegenstands ist streitig" .disputed [titleSource]
    (disputed, disputed, disputed)

def substitutionRules (c : Case) (f : Performance) : List (Branch String) :=
  let (ordinary, land, ship) := f.assetTypes
  let base := f.qualifies c [titleSource, substitutePledgeSource, landSecuritySource, shipSecuritySource]
  let performedAt := tick f.occurred
  [emit "1287-creditor-acquires-the-asset-delivered-in-performance" [titleSource] f.asset
    s!"Mit der entsprechend bewirkten Leistung erwirbt {c.relationship.creditor} den konkret geleisteten Gegenstand."
    (.all [base, .any [ordinary, land, ship]]) performedAt,
   emit "1287-pledgee-acquires-a-substitute-pledge-on-the-asset" [substitutePledgeSource] f.asset
    s!"Mit der entsprechend bewirkten Leistung erwirbt {c.pledge.holder} das Pfandrecht an dem konkret geleisteten Gegenstand."
    (.all [base, ordinary]) performedAt,
   emit "1287-pledgee-acquires-a-security-mortgage-on-delivered-land" [landSecuritySource] f.asset
    s!"Mit der Eigentumsübertragung am konkret bezeichneten Grundstück erwirbt {c.pledge.holder} eine Sicherungshypothek."
    (.all [base, land]) performedAt,
   emit "1287-pledgee-acquires-a-ship-mortgage-on-the-registered-vessel" [shipSecuritySource] f.asset
    s!"Mit der Eigentumsübertragung am eingetragenen Schiff oder Schiffsbauwerk erwirbt {c.pledge.holder} eine Schiffshypothek."
    (.all [base, ship]) performedAt]

private def Performance.jointlyCollectedMoney (f : Performance) (refs : List String) : Guard :=
  match f.route, f.kind with
  | .section1281, .money _ => .top
  | .unknown, _ | _, .unknown => gap "Geld aus einer Einziehung nach § 1281" refs
  | .disputed, _ | _, .disputed => premise "Rechtsart oder Weg der Geldeinziehung ist streitig" .disputed refs
  | _, _ => .bottom

private def Performance.solelyCollectedMoney (f : Performance) (refs : List String) : Guard :=
  match f.route, f.kind with
  | .section1282 _, .money _ => .top
  | .unknown, _ | _, .unknown => gap "Geld aus einer wirksamen Einziehung nach § 1282" refs
  | .disputed, _ | _, .disputed => premise "Rechtsart oder Weg der Geldeinziehung ist streitig" .disputed refs
  | _, _ => .bottom

structure InvestmentScope where
  pledge : RightPledgeKey
  collection : String
  atTime : Observation
  portion : Money
  withoutAdverseEffectOnPledgeesInterestPracticable : Evidence := .unknown
  certifiedPortionForThisCollection : Evidence := .unknown
  deriving Repr

def InvestmentScope.qualifies (n : InvestmentScope) (c : Case) (f : Performance) : Guard :=
  let refs := [investSource]
  .all [matched (n.pledge == c.pledge.key && n.collection == f.id)
    "Die Anlage betrifft genau den aus derselben Forderung eingezogenen Geldbetrag" refs,
  n.atTime.seen c.pledge.right.asOf "Konkrete Prüfung des zur Anlage bestimmten Betrags" refs,
  ordered f.occurred n.atTime Moment.noLaterThan "Anlageprüfung bezieht sich auf bereits eingezogenes Geld" refs,
  premise "Die Anlage ist in diesem Umfang ohne Beeinträchtigung des Pfandgläubigerinteresses tunlich"
    n.withoutAdverseEffectOnPledgeesInterestPracticable refs,
  premise "Der zu beurteilende Geldteil stammt genau aus dieser Einziehung" n.certifiedPortionForThisCollection refs,
  match f.kind with
  | .money amount => .all [matched (n.portion.currencyUnit == amount.currencyUnit) "Anlagebetrag und eingezogener Betrag sind in derselben Einheit bestimmt" refs,
      .check "Der konkret zur Anlage bestimmte Teil des eingezogenen Geldes ist positiv und höchstens so hoch wie der Einzug"
        (0 < n.portion.units && n.portion.units ≤ amount.units)]
  | .unknown => gap "Bezifferte Einziehung einer Geldforderung" refs
  | .disputed => premise "Bezifferter Geldeinzug ist streitig" .disputed refs
  | _ => .bottom]

inductive RegulatoryInvestmentReview where
  | assessed (regulation : String) (applicableVersion : String) (legallyConformsInThisCase : Evidence)
  | unknown | disputed
  deriving Repr

structure InvestmentExecution where
  pledge : RightPledgeKey
  collection : String
  id : String
  placed : Observation
  newPledgeCreated : Observation
  instrument : String
  chosenBy : String
  securedHolder : String
  actualPlacedAndSecuredAmount : Money
  legalInvestmentUnderSection240a : RegulatoryInvestmentReview := .unknown
  effectivePlacementOfCollectedFunds : Evidence := .unknown
  pledgeLegallyEstablishedOnThisInvestment : Evidence := .unknown
  deriving Repr

def investmentRules (c : Case) (f : Performance) (n : InvestmentScope) (executed : Option InvestmentExecution := none) : List (Branch String) :=
  let refs := [investSource, simultaneousSource, choosesSource]
  let base := .all [f.qualifies c refs, f.jointlyCollectedMoney refs, n.qualifies c f]
  let actual := match executed with
    | none => gap "Tatsächliche Anlage und gleichzeitig bestelltes Pfandrecht an dieser Anlage" refs
    | some e => .all [matched (e.pledge == c.pledge.key && e.collection == f.id && e.chosenBy == c.relationship.creditor &&
        e.securedHolder == c.pledge.holder) "Tatsächliche Anlageentscheidung, Beträge und neue Pfandposition betreffen dieselbe Einziehung und dieselben Rollen" refs,
      .check "Konkrete Anlage und Anlageinstrument sind bezeichnet" (!e.id.isEmpty && !e.instrument.isEmpty),
      .check "Angelegter Betrag und Betrag des konkret geprüften Anlageumfangs stimmen überein"
        (e.actualPlacedAndSecuredAmount.units == n.portion.units && e.actualPlacedAndSecuredAmount.currencyUnit == n.portion.currencyUnit),
      e.placed.seen c.pledge.right.asOf "Festgestellte Anlegung" refs,
      e.newPledgeCreated.seen c.pledge.right.asOf "Festgestellte Bestellung des Pfandes an der Anlage" refs,
      ordered f.occurred e.placed Moment.noLaterThan "Tatsächliche Anlegung folgt der Einziehung" refs,
      ordered e.placed e.newPledgeCreated same "Anlegung und Neubestellung des Pfandrechts geschehen beim selben Rechtsvorgang gleichzeitig" refs,
      premise "Eingezogenes Geld wurde konkret und wirksam auf dem bezeichneten Weg angelegt" e.effectivePlacementOfCollectedFunds refs,
      premise "Pfandrecht an genau dieser Anlage ist für genau die bezeichnete Sicherungsforderung wirksam bestellt"
        e.pledgeLegallyEstablishedOnThisInvestment refs,
      match e.legalInvestmentUnderSection240a with
      | .assessed regulation version legal => .all [.check "Rechtsverordnung nach § 240a und ihre maßgebliche Fassung sind konkret bezeichnet"
          (!regulation.isEmpty && !version.isEmpty), premise "Genau diese Anlagenform ist nach dem beigebrachten Rechtbefund in dieser Fassung zulässig" legal refs]
      | .unknown => gap "Einschlägige Verordnung nach § 240a samt Rechtsprüfung des konkreten Instruments" refs
      | .disputed => premise "Verordnung, Fassungsstand oder konkrete Zulässigkeit der Anlegung ist streitig" .disputed refs]
  [emit "1288-creditor-owes-cooperation-in-suitable-regulatory-investment" [investSource] f.id
     s!"{c.relationship.creditor} muss gegenüber {c.pledge.holder} an der gesetzlich vorgesehenen Anlage des bestimmten Geldteils mitwirken."
     base (tick n.atTime),
   emit "1288-pledgee-owes-cooperation-in-suitable-regulatory-investment" [investSource] f.id
     s!"{c.pledge.holder} muss gegenüber {c.relationship.creditor} an der gesetzlich vorgesehenen Anlage des bestimmten Geldteils mitwirken."
     base (tick n.atTime),
   emit "1288-investment-plan-requires-simultaneous-creation-of-pledge" [simultaneousSource] f.id
     "Für die gesetzlich vorgesehene Anlage ist gleichzeitig das Pfandrecht zugunsten des Pfandgläubigers zu bestellen." base (tick n.atTime),
   emit "1288-creditor-selects-kind-of-investment" [choosesSource] f.id
     s!"{c.relationship.creditor} bestimmt die Art der nach § 1288 Abs. 1 zu beurteilenden Anlegung." base (tick n.atTime),
   emit "1288-actual-investment-and-simultaneous-pledge-verified" [investSource, simultaneousSource] f.id
     "Anlage des eingezogenen Geldes und gleichzeitige wirksame Pfandbestellung entsprechen den konkret geprüften Voraussetzungen."
     (.all [base, actual]) (executed.bind (fun e => tick e.placed))]

structure CreditAllocation where
  pledge : RightPledgeKey
  collection : String
  atTime : Observation
  portionDueForSatisfaction : Money
  securedBalance : Money
  qualifiesAsOwedPortionOfThisCollection : Evidence := .unknown
  deriving Repr

def CreditAllocation.qualifies (n : CreditAllocation) (c : Case) (f : Performance) : Guard :=
  let refs := [creditSource]
  .all [f.qualifies c refs, f.solelyCollectedMoney refs,
    matched (n.pledge == c.pledge.key && n.collection == f.id) "Befriedigungsbetrag gehört zur konkreten Einziehung derselben Sicherungsposition" refs,
    ordered n.atTime f.occurred same "Rechtlich maßgeblicher Befriedigungsbetrag ist beim konkreten Einzug geprüft" refs,
    premise "Genau dieser Teil des eingezogenen Geldes gebührt dem Pfandgläubiger zur Befriedigung der gesicherten Forderung"
      n.qualifiesAsOwedPortionOfThisCollection refs,
    match f.kind with
    | .money collected => .all [matched (n.portionDueForSatisfaction.currencyUnit == n.securedBalance.currencyUnit &&
          n.securedBalance.currencyUnit == collected.currencyUnit) "Beträge sind rechtlich in derselben Werteinheit beziffert" refs,
        if n.portionDueForSatisfaction.units ≤ collected.units && n.portionDueForSatisfaction.units ≤ n.securedBalance.units then
          .check "Der zur Befriedigung zugeordnete Teilbetrag ist positiv" (0 < n.portionDueForSatisfaction.units)
        else premise "Der zur Befriedigung zugeordnete Betrag widerspricht dem belegten Einzug oder der noch offenen Sicherungsforderung" .disputed refs]
    | .unknown => gap "Betrag des tatsächlich eingezogenen Geldes" refs
    | .disputed => premise "Art der eingezogenen Leistung ist streitig" .disputed refs
    | _ => .bottom]

def creditRule (c : Case) (f : Performance) (n : CreditAllocation) : Branch String :=
  let guard := n.qualifies c f
  let result := if guard.established then
    s!"Die Sicherungsforderung gilt im belegten Umfang von {n.portionDueForSatisfaction.units} {n.portionDueForSatisfaction.currencyUnit} als von {c.relationship.creditor} berichtigt."
  else "Der nach § 1288 Abs. 2 maßgebliche Umfang der Berichtigtfiktion ist zu prüfen."
  emit "1288-sole-collection-credits-the-allocated-satisfaction-amount" [creditSource] c.pledge.key.claim
    result guard (tick f.occurred)

namespace Examples

open PledgeEnding.Examples (date atDate)
open PledgedClaimCollection.Examples (immature mature tender matureTender statutoryLimit earlyTime lateTime defaultsFor)

def jointMoney : Performance :=
  ⟨immature.pledge.key, tender.id, earlyTime, tender, "eingezogener Geldbetrag K60", .money ⟨30000, "Cent"⟩,
    .section1281, .yes, .yes⟩

def soleMoney : Performance :=
  ⟨mature.pledge.key, matureTender.id, lateTime, matureTender, "späterer Geldeinzug K61", .money ⟨30000, "Cent"⟩,
    .section1282 (some statutoryLimit), .yes, .yes⟩

def thingCase (asset : String) : Case :=
  let k : RightPledgeKey := {immature.pledge.key with
    id := "Forderungspfand auf Leistung von " ++ asset
    right := "Bezeichneter Anspruch auf Übertragung von " ++ asset}
  {immature with
    pledge := {immature.pledge with right := {immature.pledge.right with key := k}}
    relationship := {immature.relationship with key := k, debtor := "Schuldner der Sachleistung"}
    readiness := {immature.readiness with key := k}
    performance := .specificThing asset .yes
    reviewOfAgreements := defaultsFor k earlyTime}

def transfer (asset : String) (kind : PerformedAssetKind) : Performance :=
  let c := thingCase asset
  let id := "Übereignung von " ++ asset
  let offer : Tender := ⟨c.pledge.key, id, c.relationship.debtor, earlyTime,
    .joint c.relationship.creditor c.pledge.holder .yes, .yes, none⟩
  ⟨c.pledge.key, id, earlyTime, offer, asset, kind, .section1281, .yes, .yes⟩

def land := "Flurstück Waldgarten W18"
def vessel := "Eingetragenes Schiff Falke"
def construction := "Eingetragenes Schiffsbauwerk K7"

def investmentScope : InvestmentScope :=
  ⟨immature.pledge.key, jointMoney.id, atDate 6 8, ⟨24000, "Cent"⟩, .yes, .yes⟩

def recordedPlacement : InvestmentExecution :=
  ⟨immature.pledge.key, jointMoney.id, "Anlagevorgang A31", atDate 6 9, atDate 6 9,
    "Anlagekonto R17", immature.relationship.creditor, immature.pledge.holder, ⟨24000, "Cent"⟩, .unknown, .yes, .yes⟩

def allocated : CreditAllocation :=
  ⟨mature.pledge.key, soleMoney.id, lateTime, ⟨25000, "Cent"⟩, ⟨50000, "Cent"⟩, .yes⟩

private def status (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  (rows.find? (·.id == id)).any (fun b => b.guard.established polarity)

private abbrev openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false

set_option maxHeartbeats 8500000
set_option maxRecDepth 16000

theorem completed_performance_transfers_title_and_selects_the_exact_security :
    let title := "1287-creditor-acquires-the-asset-delivered-in-performance"
    let ordinary := "1287-pledgee-acquires-a-substitute-pledge-on-the-asset"
    let securedLand := "1287-pledgee-acquires-a-security-mortgage-on-delivered-land"
    let securedShip := "1287-pledgee-acquires-a-ship-mortgage-on-the-registered-vessel"
    let landRows := substitutionRules (thingCase land) (transfer land .landTitle)
    let shipRows := substitutionRules (thingCase vessel) (transfer vessel .registeredShipTitle)
    let hullRows := substitutionRules (thingCase construction) (transfer construction .registeredConstructionTitle)
    let cash := substitutionRules immature jointMoney
    let merelyOffered := {jointMoney with legallyPerformedInTheIdentifiedExtent := .unknown}
    status landRows title = true ∧ status landRows securedLand = true ∧ status landRows ordinary false = true ∧
    status shipRows title = true ∧ status shipRows securedShip = true ∧ status shipRows ordinary false = true ∧
    status hullRows securedShip = true ∧ status cash title = true ∧ status cash ordinary = true ∧
    status (substitutionRules immature merelyOffered) title = false ∧
    status (substitutionRules immature merelyOffered) title false = false := by decide

theorem joint_investment_obligations_require_practicability_and_separate_regulatory_execution :
    let owner := "1288-creditor-owes-cooperation-in-suitable-regulatory-investment"
    let secured := "1288-pledgee-owes-cooperation-in-suitable-regulatory-investment"
    let sameEvent := "1288-investment-plan-requires-simultaneous-creation-of-pledge"
    let choice := "1288-creditor-selects-kind-of-investment"
    let execution := "1288-actual-investment-and-simultaneous-pledge-verified"
    let openRegulation := investmentRules immature jointMoney investmentScope (some recordedPlacement)
    let untimely := investmentRules immature jointMoney investmentScope (some {recordedPlacement with newPledgeCreated := atDate 6 10})
    let impossible := investmentRules immature jointMoney {investmentScope with withoutAdverseEffectOnPledgeesInterestPracticable := .no}
    status openRegulation owner = true ∧ status openRegulation secured = true ∧
    status openRegulation choice = true ∧ status openRegulation sameEvent = true ∧
    status openRegulation execution = false ∧ status openRegulation execution false = false ∧
    status untimely execution false = true ∧ status impossible owner false = true := by decide

theorem credit_requires_actual_sole_collection_and_the_lawfully_allocated_amount :
    let excess := {allocated with portionDueForSatisfaction := ⟨31000, "Cent"⟩}
    let unrelated := {allocated with collection := "Anderer Einzug"}
    let offered := {soleMoney with legallyPerformedInTheIdentifiedExtent := .unknown}
    (creditRule mature soleMoney allocated).supported = true ∧
    openGuard (creditRule mature soleMoney excess).guard ∧
    openGuard (creditRule mature soleMoney unrelated).guard ∧
    openGuard (creditRule mature offered allocated).guard ∧
    (creditRule immature jointMoney {allocated with collection := jointMoney.id, atTime := earlyTime}).guard.established false = true := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"PC-" ++ id, description, rows, (date 8 25).tick?, [], []⟩

def cases : List PackageCase := [
  demo "1287-OWNERSHIP-AND-PLEDGE-ON-RECEIVED-MONEY"
    "Die Schuldnerin hat nach § 1281 an beide Rechtsinhaber geleistet. Die Forderungsgläubigerin erhält Eigentum am geleisteten Geld, und der Pfandgläubiger erhält daran das gesetzliche Ersatzpfand."
    (substitutionRules immature jointMoney),
  demo "1287-TRANSFERRED-LAND-YIELDS-SECURITY-MORTGAGE"
    "Die unter § 1281 geprüfte Leistung besteht in der wirksamen Eigentumsübertragung am konkret bezeichneten Grundstück. Die dingliche Folge betrifft dieses Grundstück."
    (substitutionRules (thingCase land) (transfer land .landTitle)),
  demo "1287-TRANSFERRED-REGISTERED-SHIP-YIELDS-SHIP-MORTGAGE"
    "Die Zugehörigkeit eines eingetragenen Schiffes und die wirksame Übertragung als die konkret geschuldete Leistung sind festgestellt."
    (substitutionRules (thingCase vessel) (transfer vessel .registeredShipTitle)),
  demo "1287-REGISTERED-CONSTRUCTION-YIELDS-SHIP-MORTGAGE"
    "Die tatsächlich bewirkte Leistung ist die rechtlich festgestellte Eigentumsübertragung am eingetragenen Schiffsbauwerk."
    (substitutionRules (thingCase construction) (transfer construction .registeredConstructionTitle)),
  demo "1287-OFFER-WITHOUT-COMPLETED-PERFORMANCE"
    "Die Schuldnerin bietet die Leistung ordnungsgemäß an. Dass die konkrete Leistung tatsächlich bewirkt wurde, ist offen."
    (substitutionRules immature {jointMoney with legallyPerformedInTheIdentifiedExtent := .unknown}),
  demo "1288-JOINT-INVESTMENT-AND-THE-APPLICABLE-REGULATION-OPEN"
    "Ein Geldbetrag wurde zulässig gemeinschaftlich eingezogen. Die Anlage eines rechtlich zugeordneten Teils ist ohne Beeinträchtigung des Pfandgläubigerinteresses tunlich. Die Zulässigkeit des konkreten Instruments nach der einschlägigen Verordnung ist noch offen."
    (investmentRules immature jointMoney investmentScope (some recordedPlacement)),
  demo "1288-SUBSEQUENT-INSTEAD-OF-SIMULTANEOUS-PLEDGE"
    "Nach dem belegten Anlegen des Betrags wird das Pfandrecht an der Anlage erst am folgenden Tag bestellt."
    (investmentRules immature jointMoney investmentScope (some {recordedPlacement with newPledgeCreated := atDate 6 10})),
  demo "1288-PLACEMENT-WOULD-HARM-PLEDGEES-INTEREST"
    "Die Anlage des bestimmten Teilbetrags wäre nach der beigebrachten Beurteilung im geprüften Umfang mit einer Beeinträchtigung des Pfandgläubigerinteresses verbunden."
    (investmentRules immature jointMoney {investmentScope with withoutAdverseEffectOnPledgeesInterestPracticable := .no}),
  demo "1288-SOLE-COLLECTION-CREDITS-ALLOCATED-AMOUNT"
    "Der Pfandgläubiger zieht nach Eintritt der Pfandreife 30.000 Cent allein ein. Aus genau diesem Betrag gebühren ihm im gegenwärtig noch offenen Stand der Sicherungsforderung 25.000 Cent zur Befriedigung."
    [creditRule mature soleMoney allocated],
  demo "1288-ALLOCATION-EXCEEDS-COLLECTION"
    "Der Pfandgläubiger hat nachweislich 30.000 Cent eingezogen. Ein zweiter Befund weist ihm daraus 31.000 Cent zur konkreten Befriedigung zu."
    [creditRule mature soleMoney {allocated with portionDueForSatisfaction := ⟨31000, "Cent"⟩}]]

end Examples

def package : Package := ⟨"pledged-claim-proceeds", "Leistungswirkungen und Anlage bei verpfändeten Forderungen §§ 1287–1288 BGB", Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimProceeds
