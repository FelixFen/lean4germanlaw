import GermanLegalLean.Statutes.BGB.PledgedClaimPriority

namespace GermanLegalLean.BGB.SpecialPledgeObjects

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeKey)

abbrev chargeSource := "bgb.1291.1.claim-pledge-rules-apply-to-land-and-annuity-charges"
abbrev orderSource := "bgb.1292.1.agreement-and-delivery-of-endorsed-order-paper"
abbrev bearerSource := "bgb.1293.1.movable-pledge-rules-apply-to-bearer-paper"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard :=
  .fact label value refs

private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs

def sameTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

def timeGuard (x y : Observation) (relation : Moment → Moment → Bool)
    (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (relation a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => .bottom
  | _, _ => gap label refs

def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def matched (fits : Bool) (label : String) (refs : List String) : Guard :=
  if fits then .top else gap label refs

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard)
    (when : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then when else none⟩

inductive CollateralKind where
  | landCharge | annuityCharge
  | billOfExchange (transferableByEndorsement : Evidence)
  | otherOrderPaper (transferableByEndorsement : Evidence)
  | bearerPaper | otherSecurity | other | unknown | disputed
  deriving Repr

structure ObjectAt where
  key : RightPledgeKey
  atTime : Observation
  asOf : Moment
  kind : CollateralKind
  classificationOfThisCollateral : Evidence := .unknown
  pinnedLawApplies : Evidence := .unknown
  deriving Repr

def ObjectAt.scope (f : ObjectAt) (refs : List String) : Guard := .all [
  .check "Pfandposition, Gegenstand, gesicherte Forderung und Umfang sind einzeln bezeichnet" f.key.hasIdentifiers,
  f.atTime.seen f.asOf "Die Einordnung betrifft die bezeichnete rechtlich maßgebliche Zeitmarke" refs,
  premise "Die Rechtsart dieses Gegenstands im geprüften Umfang ist festgestellt" f.classificationOfThisCollateral refs,
  premise "Der gepinnte Wortlaut ist für diese Rechtsfrage zeitlich geprüft" f.pinnedLawApplies refs]

private def ObjectAt.classifies (f : ObjectAt) (refs : List String)
    (check : CollateralKind → Guard) : Guard :=
  let scope := f.scope refs
  if !scope.established then scope else
  .all [scope, match f.kind with
    | .unknown => gap "Die Rechtsart des konkreten Pfandgegenstands ist offen" refs
    | .disputed => premise "Die Rechtsart des konkreten Pfandgegenstands ist streitig" .disputed refs
    | kind => check kind]

def ObjectAt.charge (f : ObjectAt) : Guard := f.classifies [chargeSource] fun
  | .landCharge | .annuityCharge => .top
  | _ => .bottom

def ObjectAt.orderPaper (f : ObjectAt) (refs : List String) : Guard := f.classifies refs fun
  | .billOfExchange e | .otherOrderPaper e =>
    premise "Dieses Wertpapier kann durch Indossament übertragen werden" e refs
  | _ => .bottom

def ObjectAt.bearerPaper (f : ObjectAt) : Guard := f.classifies [bearerSource] fun
  | .bearerPaper => .top
  | _ => .bottom

def ObjectAt.collectionPaper (f : ObjectAt) (refs : List String) : Guard := f.classifies refs fun
  | .billOfExchange _ | .bearerPaper => .top
  | .otherOrderPaper e => premise "Dieses andere Wertpapier kann durch Indossament übertragen werden" e refs
  | _ => .bottom

def ObjectAt.securityPaper (f : ObjectAt) (refs : List String) : Guard := f.classifies refs fun
  | .billOfExchange _ | .bearerPaper | .otherOrderPaper _ | .otherSecurity => .top
  | _ => .bottom

def chargeRegimeRule (f : ObjectAt) : Branch String :=
  emit "1291-claim-pledge-rules-apply-to-land-or-annuity-charge" [chargeSource] f.key.subject
    "Für das Pfandrecht an der bezeichneten Grundschuld oder Rentenschuld gelten die Vorschriften über das Forderungspfand."
    f.charge (tick f.atTime)

def adaptedChargeCollectionRule (f : ObjectAt) (r : PledgedClaimPriority.RankedCollection)
    (adjustedLegalRolesAndExactExtent : Evidence) : Branch String :=
  let checked := PledgedClaimPriority.rankedCollectionRule r
  let refs := chargeSource :: checked.sources
  let guard := Guard.all [f.charge,
    matched (r.priority.position.key == f.key)
      "Die entsprechend geprüfte Einziehung betrifft genau das Pfandrecht an dieser Grund- oder Rentenschuld" refs,
    timeGuard r.priority.position.right.time f.atTime sameTime
      "Einziehungs- und Rangprüfung betreffen den gewählten Stichtag" refs,
    premise "Schuldner, Berechtigte, Leistungsumfang und alle erforderlichen Besonderheiten der entsprechenden Anwendung sind rechtlich zugeordnet"
      adjustedLegalRolesAndExactExtent refs,
    checked.guard]
  emit "1291-specific-charge-collection-matches-the-corresponding-claim-rules" refs f.key.subject
    "Das konkrete Einziehungsverlangen erfüllt in entsprechend zugeordneten Rollen die geprüften Regeln über das Forderungspfand."
    guard checked.eventAt

structure PledgeAgreement where
  key : RightPledgeKey
  creditor : String
  pledgee : String
  concluded : Observation
  conclusiveAndLegallyEffectiveForThisPledge : Evidence := .unknown
  deriving Repr

structure Endorsement where
  paper : String
  entered : Observation
  validForTheIdentifiedPaperAndAcquisition : Evidence := .unknown
  deriving Repr

structure Delivery where
  paper : String
  recipient : String
  handedOver : Observation
  legallyDeliversToTheIdentifiedPledgee : Evidence := .unknown
  deriving Repr

structure OrderGrant where
  object : ObjectAt
  agreement : PledgeAgreement
  endorsement : Endorsement
  delivery : Delivery
  actsLegallyCombineForTheSameGrant : Evidence := .unknown
  deriving Repr

private def OrderGrant.completed (g : OrderGrant) : Option Tick := do
  let agreement ← g.agreement.concluded.when?
  let delivery ← g.delivery.handedOver.when?
  (if agreement.noLaterThan delivery then delivery else agreement).tick?

def OrderGrant.qualifies (g : OrderGrant) : Guard :=
  let refs := [orderSource]
  let f := g.object
  let a := g.agreement
  .all [f.orderPaper refs,
    matched (a.key == f.key && g.endorsement.paper == f.key.right && g.delivery.paper == f.key.right)
      "Einigung, Indossament und Übergabe betreffen dasselbe konkret bezeichnete Papier und dieselbe Verpfändung" refs,
    .check "Gläubiger und Pfandgläubiger sind als verschiedene Beteiligte der Einigung bestimmt"
      (!a.creditor.isEmpty && !a.pledgee.isEmpty && a.creditor != a.pledgee),
    premise "Der Gläubiger und der Pfandgläubiger haben sich für diese Verpfändung wirksam geeinigt"
      a.conclusiveAndLegallyEffectiveForThisPledge refs,
    timeGuard a.concluded f.atTime Moment.noLaterThan "Dingliche Einigung liegt spätestens beim geprüften Zeitpunkt vor" refs,
    premise "Ein rechtlich wirksames Indossament betrifft das Papier und den vorgesehenen Erwerb"
      g.endorsement.validForTheIdentifiedPaperAndAcquisition refs,
    timeGuard g.endorsement.entered g.delivery.handedOver Moment.noLaterThan
      "Bei der Übergabe ist das konkret übergebene Papier bereits indossiert" refs,
    .check "Das Papier wird dem in der Einigung bezeichneten Pfandgläubiger übergeben"
      (g.delivery.recipient == a.pledgee),
    premise "Die Übergabe des bezeichneten indossierten Papiers an den Pfandgläubiger ist rechtlich wirksam"
      g.delivery.legallyDeliversToTheIdentifiedPledgee refs,
    timeGuard g.delivery.handedOver f.atTime Moment.noLaterThan "Die Übergabe ist beim geprüften Zeitpunkt vollzogen" refs,
    premise "Einigung, Indossament und Übergabe gehören wirksam zur selben Bestellung und ihre Voraussetzungen bestehen beim Vollzug"
      g.actsLegallyCombineForTheSameGrant refs]

def orderFormationRule (g : OrderGrant) : Branch String :=
  emit "1292-pledge-created-by-agreement-and-delivery-of-endorsed-paper" [orderSource] g.object.key.subject
    "Mit Einigung und Übergabe des rechtlich indossierten Papiers ist diese Verpfändung vollzogen."
    g.qualifies g.completed

def bearerRegimeRule (f : ObjectAt) : Branch String :=
  emit "1293-movable-pledge-rules-apply-to-bearer-paper" [bearerSource] f.key.subject
    "Die Vorschriften über das Pfandrecht an beweglichen Sachen gelten für das bezeichnete Inhaberpapier."
    f.bearerPaper (tick f.atTime)

def adaptedBearerFormationRule (f : ObjectAt) (g : MovablePledges.PledgeCase)
    (mode : MovablePledges.PledgeMode) (exactPaperAndPledgedExtent : Evidence) : Branch String :=
  let refs := [bearerSource, MovablePledges.movableSecuritySource]
  let verifiedPaper := {g with exceptionsToLoss.instrument := .bearerPaper}
  let guard := Guard.all [f.bearerPaper,
    matched (g.context.id == f.key.id && g.context.object.thing.id == f.key.right && g.claim.id == f.key.claim)
      "Die Prüfung des beweglichen Pfands betrifft dieselbe Urkunde, Pfandposition und Sicherungsforderung" refs,
    timeGuard g.completed f.atTime Moment.noLaterThan "Besitz- und Bestellvorgänge liegen spätestens beim Prüfzeitpunkt vor" refs,
    premise "Inhaberpapier und Bestellungsprüfung stimmen auch hinsichtlich des konkreten Umfangs überein"
      exactPaperAndPledgedExtent refs,
    verifiedPaper.establishedBy mode]
  emit "1293-particular-bearer-paper-pledge-created-under-movable-rules" refs f.key.subject
    "Die Verpfändung des bezeichneten Inhaberpapiers ist nach den hier geltenden Regeln für bewegliche Sachen vollzogen."
    guard (tick g.completed)

namespace Examples

open PledgeEnding.Examples (date atDate createPledge)

def swap : ObjectAt :=
  ⟨⟨"Wechselpfand W60","Wechsel W6","Sicherungsforderung F60","Wechsel im gesamten Umfang"⟩,
    atDate 6 13,date 8 25,.billOfExchange .yes,.yes,.yes⟩

def otherOrder : ObjectAt :=
  {swap with key.right := "Indossabler Orderscheck S60", kind := .otherOrderPaper .yes}

def bearer : ObjectAt :=
  {swap with key.right := "Inhaberschuldverschreibung P70", kind := .bearerPaper}

private def formation (f : ObjectAt) : OrderGrant :=
  ⟨f,⟨f.key,"Verpfänderin Ria","Pfandgläubigerin Bina",atDate 4 10,.yes⟩,
    ⟨f.key.right,atDate 4 11,.yes⟩,⟨f.key.right,"Pfandgläubigerin Bina",atDate 4 12,.yes⟩,.yes⟩

private def bearerFoundation : MovablePledges.PledgeCase :=
  let g := createPledge bearer.key.id ⟨⟨bearer.key.right,.movable⟩,none⟩
  {g with
    claim.id := bearer.key.claim
    agreement.claim := bearer.key.claim}

private def land (kind : CollateralKind := .landCharge) : ObjectAt :=
  let c := PledgedClaimCollection.Examples.mature
  let name := match kind with | .annuityCharge => "Rentenschuld G61" | _ => "Grundschuld G60"
  ⟨{c.pledge.key with right := name}, c.pledge.right.time,c.pledge.right.asOf,kind,.yes,.yes⟩

private def corresponding (f : ObjectAt) : PledgedClaimPriority.RankedCollection :=
  let c := PledgedClaimCollection.Examples.mature
  let g := { c with
    pledge.right.key := f.key
    relationship.key := f.key
    readiness := {c.readiness with key := f.key, mature := c.readiness.mature.map (fun x => {x with key := f.key})}
    reviewOfAgreements := PledgedClaimCollection.Examples.defaultsFor f.key f.atTime }
  let r := { PledgedClaimCollection.Examples.limitedRequest with
    pledge := f.key
    limit := some { PledgedClaimCollection.Examples.statutoryLimit with pledge := f.key } }
  ⟨⟨g.pledge,g.relationship,f.key.extent,.yes,[],.yes,[]⟩,g,r,.yes⟩

set_option maxHeartbeats 8500000
set_option maxRecDepth 16000

theorem both_real_charges_use_claim_pledge_rules_after_the_correspondence_is_matched :
    (chargeRegimeRule (land .landCharge)).supported = true ∧
    (chargeRegimeRule (land .annuityCharge)).supported = true ∧
    (chargeRegimeRule swap).guard.established false = true ∧
    (adaptedChargeCollectionRule (land .landCharge) (corresponding (land .landCharge)) .yes).supported = true ∧
    (adaptedChargeCollectionRule (land .landCharge) (corresponding (land .annuityCharge)) .yes).supported = false := by decide

theorem endorsement_and_handover_must_match_the_agreed_order_paper_pledge :
    let g := formation swap
    let late := {g with endorsement.entered := atDate 4 13}
    let other := {g with delivery.paper := otherOrder.key.right}
    let noEndorsement := {g with endorsement.validForTheIdentifiedPaperAndAcquisition := .no}
    let noHandover := {g with delivery.handedOver := .absent}
    (orderFormationRule g).eventAt.isSome = true ∧
    (orderFormationRule (formation otherOrder)).supported = true ∧
    (orderFormationRule late).guard.established false = true ∧
    (orderFormationRule other).supported = false ∧
    (orderFormationRule noEndorsement).guard.established false = true ∧
    (orderFormationRule noHandover).guard.established false = true := by decide

theorem bearer_paper_follows_movable_pledge_law_with_the_same_paper_and_secured_claim :
    (bearerRegimeRule bearer).supported = true ∧
    (bearerRegimeRule swap).guard.established false = true ∧
    (adaptedBearerFormationRule bearer bearerFoundation .byOwner .yes).supported = true ∧
    (adaptedBearerFormationRule bearer {bearerFoundation with route := .unknown} .byOwner .yes).supported = false ∧
    (adaptedBearerFormationRule bearer {bearerFoundation with claim.id := "Andere Schuld F61"} .byOwner .yes).supported = false := by decide

private def demo (id description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"SO-" ++ id,description,rows,swap.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "LAND-CHARGE-RULES" "Für eine verpfändete Grundschuld ist das Forderungspfandrecht auch auf das bestimmte Einziehungsverlangen entsprechend geprüft."
    [chargeRegimeRule (land .landCharge),adaptedChargeCollectionRule (land .landCharge) (corresponding (land .landCharge)) .yes],
  demo "ANNUITY-CHARGE-RULES" "Für die bezeichnete Rentenschuld gilt der gesetzliche Verweis auf das Forderungspfand."
    [chargeRegimeRule (land .annuityCharge)],
  demo "BILL-AGREEMENT-ENDORSEMENT-DELIVERY" "Einigung, Indossament und Übergabe betreffen denselben Wechsel. Das Papier ist bei Übergabe bereits indossiert."
    [orderFormationRule (formation swap)],
  demo "ORDER-CHEQUE-AGREEMENT-ENDORSEMENT-DELIVERY" "Der konkret bezeichnete Orderscheck kann durch Indossament übertragen werden und ist wirksam indossiert übergeben."
    [orderFormationRule (formation otherOrder)],
  demo "ENDORSEMENT-AFTER-DELIVERY" "Das Indossament liegt erst am Tag nach der geprüften Übergabe vor."
    [orderFormationRule {formation swap with endorsement.entered := atDate 4 13}],
  demo "DELIVERY-OF-DIFFERENT-PAPER" "Die Übergabe betrifft eine andere Urkunde als die Einigung und das Indossament."
    [orderFormationRule {formation swap with delivery.paper := otherOrder.key.right}],
  demo "BEARER-PAPER-MOVABLE-PLEDGE" "Das Inhaberpapier ist klassifiziert, die dingliche Einigung und Übergabe durch den Eigentümer sind im zugehörigen Fall belegt."
    [bearerRegimeRule bearer,adaptedBearerFormationRule bearer bearerFoundation .byOwner .yes],
  demo "BEARER-PAPER-POSSESSION-OPEN" "Das Inhaberpapier ist klassifiziert. Die Besitzverschaffung für die konkrete Pfandbestellung bleibt offen."
    [bearerRegimeRule bearer,adaptedBearerFormationRule bearer {bearerFoundation with route := .unknown} .byOwner .yes]
]

end Examples

def package : Package :=
  ⟨"special-pledge-objects","Grundschuld, Rentenschuld, Order- und Inhaberpapiere als Pfand §§ 1291–1293 BGB",Examples.cases⟩

end GermanLegalLean.BGB.SpecialPledgeObjects
