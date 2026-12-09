import GermanLegalLean.Statutes.BGB.MovablePledges
import GermanLegalLean.Statutes.BGB.MortgageDefensesAndRegister
import GermanLegalLean.Statutes.BGB.SetOff

namespace GermanLegalLean.BGB.PledgeIncidentsAndCare

open AvoidanceGrounds (Moment Observation)
open MovablesTitle (Object ObjectKey Fact Act)
open MovablePledges (PledgeCase PledgeMode SecuredClaimActivation)
open MortgageEstablishmentAndScope (Money)

abbrev claimSource := "bgb.1210.1.1.covers-current-scope-of-secured-claim"
abbrev interestSource := "bgb.1210.1.1.covers-interest"
abbrev penaltySource := "bgb.1210.1.1.covers-contractual-penalties"
abbrev laterActSource := "bgb.1210.1.2.no-extension-by-later-act-of-nonowner-debtor"
abbrev expensesSource := "bgb.1210.2.1.covers-expense-reimbursement"
abbrev noticeCostsSource := "bgb.1210.2.1.covers-reimbursable-termination-costs"
abbrev enforcementCostsSource := "bgb.1210.2.1.covers-reimbursable-enforcement-costs"
abbrev saleCostsSource := "bgb.1210.2.1.covers-costs-of-pledge-sale"
abbrev defenceSource := "bgb.1211.1.1.pledgor-may-raise-debtors-defences"
abbrev suretySource := "bgb.1211.1.1.pledgor-may-raise-770-defences"
abbrev heirSource := "bgb.1211.1.2.limited-heir-liability-not-a-pledge-defence"
abbrev waiverSource := "bgb.1211.2.1.debtors-waiver-does-not-remove-distinct-pledgors-defence"
abbrev produceSource := "bgb.1212.1.pledge-extends-to-separated-produce"
abbrev profitsSource := "bgb.1213.1.1.pledge-may-be-ordered-with-benefits"
abbrev doubtSource := "bgb.1213.2.1.fruit-entitlement-in-doubt-after-delivery-into-sole-possession"
abbrev obtainSource := "bgb.1214.1.1.duty-to-obtain-benefits"
abbrev accountSource := "bgb.1214.1.1.duty-to-account-for-benefits"
abbrev creditSource := "bgb.1214.2.1.net-proceeds-credited-to-owed-performance"
abbrev prioritySource := "bgb.1214.2.1.costs-and-interest-before-principal"
abbrev variationSource := "bgb.1214.3.1.deviating-terms-permitted"
abbrev custodySource := "bgb.1215.1.pledgee-must-keep-pledged-thing"

private def premise (label : String) (value : Evidence) (refs : List String) : Guard := .fact label value refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def notRuledOut (label : String) (excluded : Evidence) (refs : List String) : Guard :=
  .all [.deny (premise label excluded refs), gap "Vollständiger positiver Tatbestandsbeleg für diesen Weg" refs]
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def compareEvents (x y : Observation) (accept : Moment → Moment → Bool)
    (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (accept a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (t : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, guard, if guard.established then t else none⟩

structure PledgeKey where
  id : String
  object : ObjectKey
  deriving Repr, BEq

def pledgeKey (f : PledgeCase) : PledgeKey := ⟨f.context.id, f.context.object.key⟩

/-- Die Stellung zu einer konkreten rechtlichen Zeitmarke kann von der Stellung
    bei der Bestellung oder bei der späteren Bewertung abweichen. -/
structure PledgeAt where
  pledge : PledgeCase
  method : PledgeMode
  atTime : Observation
  holder : String
  holdsExactPledgeAtTime : Evidence := .unknown
  deriving Repr

def PledgeAt.key (p : PledgeAt) : PledgeKey := pledgeKey p.pledge

def PledgeAt.guard (p : PledgeAt) (refs : List String) : Guard :=
  .all [p.pledge.establishedBy p.method,
    p.atTime.seen p.pledge.context.asOf "Zeitpunkt, auf den sich die konkrete Pfandposition bezieht" refs,
    compareEvents p.pledge.completed p.atTime Moment.noLaterThan "Bestellung liegt bei oder vor dem Bezugszeitpunkt" refs,
    .check "Pfandgläubiger am rechtlich einschlägigen Zeitpunkt ist konkret bezeichnet" !p.holder.isEmpty,
    premise "Diese Person ist bezogen auf Bestellung und Sache zum bezeichneten Zeitpunkt Pfandgläubiger"
      p.holdsExactPledgeAtTime refs]

def PledgeAt.secures (p : PledgeAt) (a : SecuredClaimActivation) (refs : List String) : Guard :=
  let evaluated := MovablePledges.securedSatisfactionRule p.pledge p.method a
  .all [p.guard refs, evaluated.guard,
    match evaluated.eventAt, tick p.atTime with
    | some first, some atTime => .check "Sicherungsposition für diese bereits entstandene Forderung liegt beim Bezugszeitpunkt vor"
        (first ≤ atTime)
    | _, _ => gap "Entstehungszeit der konkreten Sicherungsposition im zeitlichen Prüfbereich" refs]

inductive ClaimPartKind where
  | principal | interest | contractualPenalty | otherQualifiedPart
  deriving Repr

private def ClaimPartKind.source : ClaimPartKind → String
  | .interest => interestSource
  | .contractualPenalty => penaltySource
  | _ => claimSource

structure LaterDebtAct where
  pledge : PledgeKey
  claim : String
  part : String
  act : String
  when : Observation
  debtorAtAct : String
  ownerAtAct : String
  isActOfPersonalDebtorForThisClaim : Evidence := .unknown
  ownershipAtActEstablished : Evidence := .unknown
  addsThisPartToThePersonalClaim : Evidence := .unknown
  deriving Repr

inductive ClaimOrigin where
  | independent (noLaterDebtorActAsBasis : Evidence)
  | debtorAct (evidence : LaterDebtAct)
  | unknown | disputed
  deriving Repr

structure ClaimPart where
  pledge : PledgeKey
  claim : String
  id : String
  kind : ClaimPartKind
  amount : Money
  owesThisPartAtReview : Evidence := .unknown
  origin : ClaimOrigin := .unknown
  deriving Repr

private def LaterDebtAct.matches (a : LaterDebtAct) (part : ClaimPart) : Bool :=
  a.pledge == part.pledge && a.claim == part.claim && a.part == part.id

private def ClaimPart.scope (part : ClaimPart) (p : PledgeAt) (a : SecuredClaimActivation) : Guard :=
  let refs := [claimSource, part.kind.source]
  .all [p.secures a refs,
    .check "Betragsteil gehört zur geprüften Pfandbestellung und genau der gesicherten Forderung"
      (part.pledge == p.key && part.claim == p.pledge.claim.id && !part.id.isEmpty),
    .check "Konkrete Teilforderung ist in positiven Einheiten bezeichnet" part.amount.positive,
    premise "Der Teilbetrag gehört am Bezugszeitpunkt rechtlich zum Bestand der gesicherten persönlichen Forderung"
      part.owesThisPartAtReview refs]

private def ClaimPart.afterDebtorAct (part : ClaimPart) (p : PledgeAt) (wantBlock : Bool) : Guard :=
  let refs := [laterActSource]
  match part.origin with
  | .unknown => gap "Herkunft der behaupteten Erweiterung der persönlichen Forderung" refs
  | .disputed => premise "Herkunft der behaupteten Erweiterung ist streitig" .disputed refs
  | .independent proof =>
    let without := premise "Dieser Betrag beruht auf keinem haftungserweiternden Rechtsgeschäft des persönlichen Schuldners nach der Verpfändung" proof refs
    if wantBlock then
      .all [.deny without, gap "Gegebenenfalls einschlägiger späterer Rechtsgeschäftsvorgang" refs]
    else without
  | .debtorAct a =>
    if !a.matches part then gap "Zeitbezogener Rechtsgeschäftsbefund für genau diesen Betragsteil" refs
    else
      let later := compareEvents p.pledge.completed a.when before
        "Rechtsgeschäft liegt zeitlich nach Vollzug der Verpfändung" refs
      let debtorOwned := match a.ownershipAtActEstablished with
        | .yes => .all [premise "Eigentümer beim Rechtsgeschäft ist rechtlich festgestellt" .yes refs,
            .check "Beim Rechtsgeschäft sind persönlicher Schuldner und Eigentümer dieselbe Person" (a.debtorAtAct == a.ownerAtAct)]
        | .disputed => premise "Eigentümer beim Rechtsgeschäft ist streitig" .disputed refs
        | .no | .unknown => gap "Eigentümer beim Rechtsgeschäft ist noch rechtlich festzustellen" refs
      .all [.check "Rechtsgeschäft, damaliger persönlicher Schuldner und damaliger Eigentümer sind bezeichnet"
          (!a.act.isEmpty && !a.debtorAtAct.isEmpty && !a.ownerAtAct.isEmpty),
        a.when.seen p.pledge.context.asOf "Befund zum Rechtsgeschäft, das den Betrag erweitert" refs,
        compareEvents a.when p.atTime Moment.noLaterThan "Rechtsgeschäft liegt bei oder vor dem Bezugszeitpunkt" refs,
        premise "Es ist ein Rechtsgeschäft des damaligen persönlichen Schuldners der gesicherten Forderung"
          a.isActOfPersonalDebtorForThisClaim refs,
        premise "Gerade dieses Rechtsgeschäft erweitert die persönliche Forderung um den geprüften Betrag"
          a.addsThisPartToThePersonalClaim refs,
        if wantBlock then .all [later, .deny debtorOwned] else .any [.deny later, debtorOwned]]

def claimScopeRules (p : PledgeAt) (activation : SecuredClaimActivation) (part : ClaimPart) : List (Branch String) :=
  let scope := part.scope p activation
  [branch "1210-pledge-covers-identified-claim-part" [claimSource, part.kind.source, laterActSource]
    part.id s!"Die Pfandsache haftet für diesen Teil der gesicherten Forderung ({part.amount.units} {part.amount.currencyUnit})."
    (.all [scope, part.afterDebtorAct p false]) (tick p.atTime),
   branch "1210-nonowner-debtors-later-act-does-not-extend-pledge" [laterActSource]
    part.id "Das spätere Rechtsgeschäft des persönlichen Schuldners erweitert die Pfandhaftung um diesen Betrag nicht."
    (.all [scope, part.afterDebtorAct p true]) (tick p.atTime)]

inductive AncillaryKind where
  | expenditureReimbursement | reimbursableTerminationCost | reimbursableEnforcementCost | pledgeSaleCost
  deriving Repr

private def AncillaryKind.source : AncillaryKind → String
  | .expenditureReimbursement => expensesSource
  | .reimbursableTerminationCost => noticeCostsSource
  | .reimbursableEnforcementCost => enforcementCostsSource
  | .pledgeSaleCost => saleCostsSource

structure AncillaryCost where
  pledge : PledgeKey
  creditor : String
  id : String
  kind : AncillaryKind
  amount : Money
  incurredAt : Observation := .unknown
  qualifiesAndIsOwedForThisPledge : Evidence := .unknown
  deriving Repr

def ancillaryCostRule (p : PledgeAt) (c : AncillaryCost) : Branch String :=
  let refs := [c.kind.source]
  branch "1210-pledge-covers-the-qualified-ancillary-cost" refs c.id
    s!"Die Pfandsache haftet für den konkret belegten Ersatz- oder Kostenbetrag von {c.amount.units} {c.amount.currencyUnit}."
    (.all [p.guard refs,
      .check "Gläubiger, Kostenposition und Pfandsache sind dem konkret geprüften Pfandrecht zugeordnet"
        (c.pledge == p.key && c.creditor == p.holder && !c.id.isEmpty),
      .check "Die qualifizierte Kostenposition hat einen positiven Betrag" c.amount.positive,
      c.incurredAt.seen p.pledge.context.asOf "Konkrete Verwendungen, Kosten oder Verwertungsvorgang sind eingetreten" refs,
      compareEvents c.incurredAt p.atTime Moment.noLaterThan "Kostenposition liegt beim bezogenen Haftungsbestand vor" refs,
      premise "Ersatzanspruch oder gesetzlich erfasster Kostenbetrag besteht zugunsten dieses Pfandgläubigers"
        c.qualifiesAndIsOwedForThisPledge refs]) (tick p.atTime)

structure DefenceContext where
  security : PledgeAt
  activation : SecuredClaimActivation
  pledgor : String
  debtor : String
  statutoryPledgorForThisPledge : Evidence := .unknown
  personalDebtorOfThisClaimAtTime : Evidence := .unknown
  deriving Repr

def DefenceContext.guard (c : DefenceContext) (refs : List String) : Guard :=
  .all [c.security.secures c.activation refs,
    .check "Verpfänder und persönlicher Schuldner im konkreten Sicherungsfall sind bezeichnet"
      (!c.pledgor.isEmpty && !c.debtor.isEmpty),
    premise "Diese Person ist für genau diese Pfandbestellung der Verpfänder im Sinn der Norm"
      c.statutoryPledgorForThisPledge refs,
    premise "Diese Person schuldet die bezeichnete persönliche Forderung am Bezugszeitpunkt"
      c.personalDebtorOfThisClaimAtTime refs]

structure AvoidableDebt where
  transaction : String
  claim : String
  debtor : String
  underliesThisClaim : Evidence := .unknown
  stillLegallyAvoidableByDebtor : Evidence := .unknown
  deriving Repr

structure DebtorCounterclaim where
  position : SetOff.Facts
  dueSince : Observation := .unknown
  isLegallyDueAtReview : Evidence := .unknown
  deriving Repr

private def DebtorCounterclaim.maturity (a : DebtorCounterclaim) (c : DefenceContext) (refs : List String) : Guard :=
  let current := premise "Die Fälligkeit der Schuldnerforderung ist zum Bezugszeitpunkt rechtlich festgestellt" a.isLegallyDueAtReview refs
  let began := compareEvents a.dueSince c.security.atTime Moment.noLaterThan
    "Die Schuldnerforderung ist spätestens beim Bezugszeitpunkt fällig geworden" refs
  match a.dueSince with
  | .unknown => current
  | _ =>
    if current.established && began.established false then
      premise "Aktuelle Fälligkeit ist bejaht, der belegte Fälligkeitseintritt liegt aber später oder fehlt ausdrücklich" .disputed refs
    else .all [current, began]

structure HeirLimitation where
  claim : String
  deceased : String
  heir : String
  death : Observation := .unknown
  isHeirAndPersonalDebtorForThisClaim : Evidence := .unknown
  liabilityOfThatHeirIsLimited : Evidence := .unknown
  deriving Repr

inductive DefenceKind where
  | personal (availableApartFromTheSpecificWaiver : Evidence)
  | avoidance (base : AvoidableDebt)
  | setOff (counterclaim : DebtorCounterclaim)
  | heirLimitedLiability (basis : HeirLimitation)
  | outsideSection770 | unknown | disputed
  deriving Repr

structure WaiverAct where
  pledge : PledgeKey
  claim : String
  defence : String
  byDebtor : String
  pledgorAtWaiver : String
  date : Observation
  wasPersonalDebtorAtWaiver : Evidence := .unknown
  protectedPledgorPositionAtWaiver : Evidence := .unknown
  waivesThisExistingDefence : Evidence := .unknown
  deriving Repr

inductive WaiverHistory where
  | noEffectiveWaiverEstablished (waiverExcluded : Evidence)
  | acted (document : WaiverAct)
  | unknown | disputed
  deriving Repr

structure Defence where
  id : String
  pledge : PledgeKey
  claim : String
  kind : DefenceKind
  waiver : WaiverHistory := .unknown
  deriving Repr

private def Defence.scope (d : Defence) (c : DefenceContext) (refs : List String) : Guard :=
  .all [c.guard refs,
    .check "Einrede, Pfandsache und gesicherte Forderung sind konkret und zutreffend bezeichnet"
      (!d.id.isEmpty && d.pledge == c.security.key && d.claim == c.security.pledge.claim.id)]

private def DefenceKind.links : DefenceKind → List String
  | .avoidance _ => [suretySource, MortgageDefensesAndRegister.avoidSource]
  | .setOff _ => [suretySource, MortgageDefensesAndRegister.setoffSource]
  | .outsideSection770 => [suretySource]
  | .heirLimitedLiability .. => [heirSource]
  | _ => [defenceSource]

private def DefenceKind.existingInLaw (kind : DefenceKind) (c : DefenceContext) (claim : String) : Guard :=
  let refs := kind.links
  match kind with
  | .personal available => premise "Diese Einrede steht dem persönlichen Schuldner aus einem eigenen rechtlich geprüften Grund gegen die Forderung zu, abgesehen vom bezeichneten Verzicht"
      available refs
  | .avoidance a => .all [
      .check "Anfechtbares Grundgeschäft, genau diese Forderung und persönlicher Schuldner sind verbunden"
        (!a.transaction.isEmpty && a.claim == claim && a.debtor == c.debtor),
      premise "Das bezeichnete Rechtsgeschäft liegt der Verbindlichkeit rechtlich zugrunde" a.underliesThisClaim refs,
      premise "Der persönliche Schuldner hat weiterhin ein gesetzliches Anfechtungsrecht bezüglich dieses Rechtsgeschäfts"
        a.stillLegallyAvoidableByDebtor refs]
  | .setOff a =>
    let position := a.position.current
    let active := position.claims.active
    let passive := position.claims.passive
    .all [.check "Der Pfandgläubiger wäre hier Aufrechnender mit der gesicherten Forderung gegen die Schuldnerforderung"
        (active.obligation == claim && active.creditor == c.security.holder && active.debtor == c.debtor &&
          passive.creditor == c.debtor && passive.debtor == c.security.holder),
      match tick c.security.atTime with
      | some atTime => .check "Diese Aufrechnungslage ist gerade zum Bezugszeitpunkt rechtlich geprüft"
          (position.atTime == atTime)
      | none => gap "Zeitmarke für die Aufrechnungslage dieses Forderungspaars" refs,
      a.position.ability, a.maturity c refs]
  | .heirLimitedLiability .. | .outsideSection770 => .bottom
  | .unknown => gap "Rechtlich einschlägiger Grund der konkreten Einrede" refs
  | .disputed => premise "Grund der Einrede gegen die konkrete Forderung ist streitig" .disputed refs

private def WaiverAct.scope (a : WaiverAct) (d : Defence) (c : DefenceContext) : Guard :=
  let refs := [waiverSource]
  if a.pledge != d.pledge || a.claim != d.claim || a.defence != d.id || a.byDebtor.isEmpty then
    gap "Verzichtsvorgang ist für genau diese Einrede, besicherte Forderung und Pfandbestellung zu belegen" refs
  else
    .all [compareEvents a.date c.security.atTime Moment.noLaterThan "Verzicht liegt bei oder vor dem Bezugszeitpunkt" refs,
      premise "Verzichtender war bei dieser Erklärung der persönliche Schuldner dieser Forderung" a.wasPersonalDebtorAtWaiver refs,
      premise "Persönlicher Schuldner hat auf genau diese zuvor bestehende Einrede wirksam verzichtet"
        a.waivesThisExistingDefence refs]

private def Defence.waiverPreservation (d : Defence) (c : DefenceContext) : Guard :=
  let refs := [waiverSource]
  match d.waiver with
  | .acted a => .all [a.scope d c,
      compareEvents c.security.pledge.completed a.date Moment.noLaterThan
        "Verpfänderstellung ist beim Verzicht schon begründet" refs,
      if a.pledgorAtWaiver.isEmpty then gap "Verpfänderstellung und ihre Inhaberin beim Verzicht" refs
      else .all [premise "Diese Person hatte die von der Einrede geschützte Verpfänderstellung beim Verzicht"
          a.protectedPledgorPositionAtWaiver refs,
        .check "Beim Verzicht sind Verpfänder und verzichtender persönlicher Schuldner verschieden"
          (a.pledgorAtWaiver != a.byDebtor)],
      .check "Der geprüfte Verpfänder ist eine andere Person als der Verzichterklärende"
        (c.pledgor != a.byDebtor)]
  | .noEffectiveWaiverEstablished excluded => notRuledOut "Wirksamer Verzicht ist für diese Einrede ausgeschlossen" excluded refs
  | .unknown => gap "Verzicht des persönlichen Schuldners auf gerade diese Einrede" refs
  | .disputed => premise "Rechtlich erheblicher Verzicht auf diese Einrede ist streitig" .disputed refs

private def Defence.clearDespiteWaiver (d : Defence) (c : DefenceContext) : Guard :=
  let refs := [waiverSource]
  match d.waiver with
  | .noEffectiveWaiverEstablished excluded => premise "Ein für diese Einrede beim Bezugszeitpunkt wirksamer Verzicht ist für den Fall ausdrücklich ausgeschlossen"
      excluded refs
  | .acted a => .any [d.waiverPreservation c, .deny (a.scope d c)]
  | .unknown => gap "Verzichtslage für diese Einrede" refs
  | .disputed => premise "Einredebezogene Verzichtslage ist streitig" .disputed refs

private def Defence.limitedHeirGround (d : Defence) (c : DefenceContext) : Guard :=
  let refs := [heirSource]
  match d.kind with
  | .heirLimitedLiability a => .all [
      .check "Erbe ist der persönliche Schuldner dieser Forderung und der Verstorbene ist bezeichnet"
        (a.claim == d.claim && a.heir == c.debtor && !a.deceased.isEmpty && a.deceased != a.heir),
      compareEvents a.death c.security.atTime Moment.noLaterThan
        "Tod des persönlichen Schuldners liegt beim Bezugszeitpunkt vor" refs,
      premise "Persönlicher Schuldner wurde Erbe des Verstorbenen für die geprüfte Schuld" a.isHeirAndPersonalDebtorForThisClaim refs,
      premise "Haftung genau dieses Erben für die Schuld ist beschränkt" a.liabilityOfThatHeirIsLimited refs]
  | .unknown => gap "Einredefrage beruht gerade auf begrenzter Erbenhaftung nach dem Tod des Schuldners" refs
  | .disputed => premise "Einredefrage und Umfang der Erbenhaftung sind streitig" .disputed refs
  | _ => .bottom

def defenceRules (c : DefenceContext) (d : Defence) : List (Branch String) :=
  let refs := d.kind.links
  let source := if refs.contains suretySource then suretySource else defenceSource
  let existing := Guard.all [d.scope c refs, d.kind.existingInLaw c d.claim]
  [branch "1211-pledgor-may-raise-the-identified-defence" (source :: refs) d.id
    "Der Verpfänder kann sich gegenüber diesem Pfandgläubiger hinsichtlich der gesicherten Forderung auf die konkret geprüfte Einrede berufen."
    (.all [existing, d.clearDespiteWaiver c]) (tick c.security.atTime),
   branch "1211-cannot-rely-on-limited-heir-liability" [heirSource] d.id
    "Der Verpfänder kann gerade die beschränkte Haftung des Erben nicht als hindernisbegründende Einrede aus § 1211 Abs. 1 anführen."
    (.all [d.scope c [heirSource], d.limitedHeirGround c]) (tick c.security.atTime),
   branch "1211-distinct-pledgor-keeps-the-defence-after-debtors-waiver" [waiverSource] d.id
    "Der wirksame Verzicht des persönlichen Schuldners beseitigt die geprüfte Einrede des davon verschiedenen Verpfänders nicht."
    (.all [existing, d.waiverPreservation c]) (tick c.security.atTime)]

structure SeparatedProduce where
  sourcePledge : PledgeKey
  product : Possession.Thing
  separation : Observation := .unknown
  isProduceOfThisPledgedThing : Evidence := .unknown
  actuallySeparatedFromThatThing : Evidence := .unknown
  deriving Repr

def separatedProduceRule (p : PledgeAt) (part : SeparatedProduce) : Branch String :=
  let refs := [produceSource]
  branch "1212-pledge-extends-to-the-separated-product" refs part.product.id
    "Beim Trennvorgang erstreckt sich das konkrete Pfandrecht auf dieses abgetrennte Erzeugnis. Die Regel ordnet kein Eigentum zu."
    (.all [p.guard refs, part.product.identified, part.product.isKind .movable produceSource,
      .check "Abgetrenntes Erzeugnis ist eine andere Sache und stammt aus der geprüften Pfandsache"
        (part.sourcePledge == p.key && part.product.id != p.pledge.context.object.thing.id),
      compareEvents part.separation p.atTime same "Pfandposition wird genau beim Trennereignis festgestellt" refs,
      premise "Gegenstand ist ein Erzeugnis gerade dieser Pfandsache im Sinn der Vorschrift"
        part.isProduceOfThisPledgedThing refs,
      premise "Dieses Erzeugnis wurde von derselben Pfandsache tatsächlich getrennt"
        part.actuallySeparatedFromThatThing refs]) (tick part.separation)

inductive BenefitKind where
  | fruit | advantageOfUse | unknown | disputed
  deriving Repr, BEq

structure UseKey where
  pledge : PledgeKey
  holder : String
  benefit : String
  kind : BenefitKind
  deriving Repr, BEq

structure UseAgreement where
  pledge : PledgeKey
  party : String
  agreement : String
  consentAt : Observation := .unknown
  validAndPassedToThisHolder : Evidence := .unknown
  coversSpecificBenefit : Evidence := .unknown
  deriving Repr

structure SolePossessionDelivery where
  pledge : PledgeKey
  recipient : String
  handover : Observation := .unknown
  givesSolePossessionInThisProcess : Evidence := .unknown
  thingNaturallyProducesFruit : Evidence := .unknown
  qualifiesAsDoubtCaseForFruit : Evidence := .unknown
  fruitEntitlementPassedToCurrentHolder : Evidence := .unknown
  deriving Repr

structure UseReview where
  security : PledgeAt
  request : UseKey
  legallyHasThisBenefitKind : Evidence := .unknown
  independentEndOfAnyPermissionExcluded : Evidence := .unknown
  express : Option UseAgreement := none
  inDoubt : Option SolePossessionDelivery := none
  agreementRouteExcluded : Evidence := .unknown
  doubtRouteExcluded : Evidence := .unknown
  deriving Repr

private def UseReview.scope (u : UseReview) (refs : List String) : Guard :=
  .all [u.security.guard refs,
    .check "Nutzung und Pfandgläubiger gehören zur konkret geprüften Pfandsache"
      (u.request.pledge == u.security.key && u.request.holder == u.security.holder && !u.request.benefit.isEmpty),
    premise "Ein von der Auslegungsfrage unabhängiges Ende einer etwa eingeräumten Befugnis vor diesem Zeitpunkt ist ausgeschlossen"
      u.independentEndOfAnyPermissionExcluded refs,
    match u.request.kind with
    | .fruit | .advantageOfUse => premise "Der konkrete Bezug fällt in die angegebene Nutzungsart im Sinn der §§ 99, 100"
        u.legallyHasThisBenefitKind refs
    | .unknown => gap "Rechtliche Einordnung als Frucht oder Gebrauchsvorteil im Sinn der §§ 99, 100" refs
    | .disputed => premise "Rechtliche Einordnung des Nutzungsvorteils ist streitig" .disputed refs]

private def UseAgreement.scope (a : UseAgreement) (u : UseReview) : Guard :=
  let refs := [profitsSource]
  .all [.check "Bezeichnete dingliche Bestellung mit Nutzungsbefugnis betrifft diese Pfandsache und den geprüften Pfandgläubiger"
      (a.pledge == u.request.pledge && a.party == u.request.holder && !a.agreement.isEmpty),
    compareEvents a.consentAt u.security.atTime Moment.noLaterThan
      "Rechtswirksame Bestimmung zum Nutzungsbezug liegt beim Bezugszeitpunkt vor" refs,
    premise "Nutzungsbefugnis ist durch wirksame Pfandbestellung begründbar und die Bestimmung gilt für diesen Pfandgläubiger"
      a.validAndPassedToThisHolder refs]

private def UseReview.agreementGuard (u : UseReview) : Guard :=
  let refs := [profitsSource]
  let unconfirmed := notRuledOut "Bestellabrede für den konkreten Nutzungsbezug ist ausgeschlossen" u.agreementRouteExcluded refs
  .all [u.scope refs,
    match u.express with
    | none => unconfirmed
    | some a =>
      if a.pledge != u.request.pledge || a.party != u.request.holder then unconfirmed
      else .all [a.scope u, premise "Die konkrete Art der Nutzungen wird vom Inhalt der wirksamen Abrede bereits unabhängig von der Zweifelsregel erfasst"
        a.coversSpecificBenefit refs]]

private def UseReview.doubtRemains (u : UseReview) (handover : SolePossessionDelivery) : Guard :=
  let refs := [profitsSource, doubtSource]
  let asserted := premise "Bezüglich des konkreten Fruchtbezugs verbleibt ein rechtlich relevanter Auslegungszweifel"
    handover.qualifiesAsDoubtCaseForFruit refs
  match u.express with
  | some a =>
    if (a.scope u).established && (a.coversSpecificBenefit == .yes || a.coversSpecificBenefit == .no) then
      if handover.qualifiesAsDoubtCaseForFruit == .yes then
        premise "Für denselben Fruchtbezug sind eine eindeutige Abrede und daneben ein verbleibender Auslegungszweifel behauptet" .disputed refs
      else .bottom
    else asserted
  | none => asserted

private def UseReview.doubtGuard (u : UseReview) : Guard :=
  let refs := [doubtSource]
  let unconfirmed := notRuledOut "Übergabe unter Voraussetzungen der Zweifelsregel ist ausgeschlossen" u.doubtRouteExcluded refs
  .all [u.scope refs,
    match u.request.kind with
    | .fruit => .top
    | .advantageOfUse => .bottom
    | .unknown => gap "Die Zweifelsregel erfasst die hier eingeordnete Frucht" refs
    | .disputed => premise "Fruchteigenschaft der beanspruchten Nutzung ist streitig" .disputed refs,
    match u.inDoubt with
    | none => unconfirmed
    | some a =>
      if a.pledge != u.request.pledge || a.recipient.isEmpty then unconfirmed
      else .all [
        if a.recipient == u.request.holder then .top else
          premise "Etwaige Nutzungsbefugnis dieser historischen Übergabe ist auf diesen späteren Pfandgläubiger übergegangen"
            a.fruitEntitlementPassedToCurrentHolder refs,
        compareEvents a.handover u.security.atTime Moment.noLaterThan
          "Tatsächliche Besitzübergabe liegt bei oder vor dem Bezugszeitpunkt" refs,
        premise "Bei dieser Übergabe wurde dem Pfandgläubiger Alleinbesitz verschafft"
          a.givesSolePossessionInThisProcess refs,
        premise "Es handelt sich um eine von Natur Frucht tragende Sache" a.thingNaturallyProducesFruit refs,
        u.doubtRemains a]]

def UseReview.entitled (u : UseReview) : Guard :=
  .any [u.agreementGuard, u.doubtGuard]

def benefitRules (u : UseReview) : List (Branch String) :=
  let t := tick u.security.atTime
  [branch "1213-pledgee-may-take-benefits-by-effective-terms" [profitsSource] u.request.benefit
    "Der Pfandgläubiger ist aufgrund der konkret festgestellten Bestellung oder Abrede zum Bezug dieser Nutzungen befugt."
    u.agreementGuard t,
   branch "1213-doubt-rule-supports-fruit-entitlement-after-sole-possession-delivery" [doubtSource] u.request.benefit
    "Nach belegter Übergabe zum Alleinbesitz und im rechtlich ausgewiesenen Zweifel umfasst die Befugnis den konkreten Fruchtbezug."
    u.doubtGuard t]

structure DeviatingTerm where
  use : UseKey
  id : String
  agreed : Observation := .unknown
  dulyAgreedAndEffectiveForThisUse : Evidence := .unknown
  deriving Repr

private def DeviatingTerm.guard (term : DeviatingTerm) (u : UseReview) : Guard :=
  let refs := [variationSource]
  if term.use != u.request || term.id.isEmpty then
    gap "Abweichende Bestimmung ist der konkreten Pfandsache und genau dem betroffenen Nutzungsbezug zuzuordnen" refs
  else
    .all [compareEvents term.agreed u.security.atTime Moment.noLaterThan
        "Abweichende Bestimmung ist spätestens zum Zeitpunkt des bezogenen Nutzungsverhältnisses getroffen" refs,
      premise "Die gesetzlich zulässige Abweichung ist gerade für diesen Regelungsgegenstand wirksam vereinbart und im Zeitpunkt noch anwendbar"
        term.dulyAgreedAndEffectiveForThisUse refs]

inductive DutyPolicy where
  | ordinary (deviationExcluded : Evidence)
  | modified (term : DeviatingTerm) (differentDuty : String)
  | unknown | disputed
  deriving Repr

private def DutyPolicy.ordinaryGuard (p : DutyPolicy) (u : UseReview) (source : String) : Guard :=
  let refs := [source, variationSource]
  match p with
  | .ordinary excluded => premise "Für diese konkrete Pflicht ist eine abweichende Bestimmung rechtlich ausgeschlossen"
      excluded refs
  | .modified term _ => .deny (term.guard u)
  | .unknown => gap "Abweichende Bestimmung für genau diese Pflicht" refs
  | .disputed => premise "Ob und wie von dieser Pflicht abgewichen wurde, ist streitig" .disputed refs

structure DutyPolicies where
  obtaining : DutyPolicy := .unknown
  accounting : DutyPolicy := .unknown
  deriving Repr

def yieldDutyRules (u : UseReview) (policies : DutyPolicies) : List (Branch String) :=
  let when := tick u.security.atTime
  let subject := u.request.benefit
  let duties :=
    [(obtainSource, "obtain", "Der Pfandgläubiger muss für die Gewinnung der Nutzungen sorgen.", policies.obtaining),
     (accountSource, "account", "Der Pfandgläubiger muss über die Nutzungen Rechenschaft ablegen.", policies.accounting)]
  duties.flatMap fun (source, id, label, policy) =>
    let defaultDuty := branch ("1214-pledgee-must-" ++ id) [source] subject label
      (.all [u.entitled, policy.ordinaryGuard u source]) when
    match policy with
    | .modified term text => [defaultDuty,
        branch ("1214-deviating-duty-determination-" ++ id) [source, variationSource] subject
          s!"Die wirksame abweichende Bestimmung der Pflicht ist anzuwenden. Ihr belegter Inhalt lautet: {text}"
          (.all [u.entitled, term.guard u, .check "Regelungsinhalt der Abweichung ist bezeichnet" !text.isEmpty]) when]
    | _ => [defaultDuty]

structure YieldLedger where
  use : UseKey
  id : String
  claim : String
  accountedAt : Observation := .unknown
  currencyUnit : String
  gross : Nat
  yieldObtainingCosts : Nat
  owedCosts : Nat
  owedInterest : Nat
  owedPrincipal : Nat
  realizedInThisUse : Evidence := .unknown
  actualGrossAndDeductibleYieldCosts : Evidence := .unknown
  owedAmountsInThisUnit : Evidence := .unknown
  deriving Repr

def YieldLedger.net (l : YieldLedger) : Nat := l.gross - l.yieldObtainingCosts

private def YieldLedger.guard (l : YieldLedger) (u : UseReview) : Guard :=
  let refs := [creditSource, prioritySource]
  .all [u.entitled,
    .check "Abrechnung und einheitliche Betragsgrundlage sind derselben Nutzung und der gesicherten Forderung zugeordnet"
      (l.use == u.request && l.claim == u.security.pledge.claim.id && !l.id.isEmpty && !l.currencyUnit.isEmpty),
    compareEvents l.accountedAt u.security.atTime same "Geprüfte Nutzungsposition und Ertragsanrechnung haben dieselbe rechtliche Zeitmarke" refs,
    premise "Gerade diese Nutzungen wurden im Abrechnungsvorgang tatsächlich gezogen" l.realizedInThisUse refs,
    premise s!"Bruttoertrag {l.gross} und für den Reinertrag abziehbare Gewinnungskosten {l.yieldObtainingCosts} {l.currencyUnit} sind für diesen Vorgang belegt"
      l.actualGrossAndDeductibleYieldCosts refs,
    premise s!"Die rechtlich geschuldeten und anrechenbaren Beträge in derselben Einheit sind festgestellt: Kosten {l.owedCosts}, Zinsen {l.owedInterest}, Hauptleistung {l.owedPrincipal} {l.currencyUnit}"
      l.owedAmountsInThisUnit refs]

structure CreditShares where
  costsAndInterest : Nat
  principal : Nat
  unallocated : Nat
  deriving Repr, BEq, DecidableEq

def statutoryAllocation (net charges principal : Nat) : CreditShares :=
  let chargePart := min net charges
  let principalPart := min (net - chargePart) principal
  ⟨chargePart, principalPart, net - chargePart - principalPart⟩

def principalFirstAllocation (net charges principal : Nat) : CreditShares :=
  let principalPart := min net principal
  let chargePart := min (net - principalPart) charges
  ⟨chargePart, principalPart, net - principalPart - chargePart⟩

inductive CreditPolicy where
  | ordinary (deviationExcluded : Evidence)
  | principalFirst (term : DeviatingTerm)
  | otherEffectiveTerms (term : DeviatingTerm) (legalEffect : String)
  | unknown | disputed
  deriving Repr

private def CreditPolicy.ordinaryGuard (policy : CreditPolicy) (u : UseReview) : Guard :=
  let refs := [creditSource, prioritySource, variationSource]
  match policy with
  | .ordinary excluded => premise "Für diese Ertragsanrechnung ist eine andere Regelung im rechtlich maßgeblichen Umfang ausgeschlossen"
      excluded refs
  | .principalFirst term | .otherEffectiveTerms term _ => .deny (term.guard u)
  | .unknown => gap "Etwaige wirksame andere Ertragsanrechnung" refs
  | .disputed => premise "Abweichende Bestimmung zur Ertragsanrechnung ist streitig" .disputed refs

private def CreditShares.describe (shares : CreditShares) (net : Nat) (unit : String) : String :=
  s!"Bei einem Reinertrag von {net} {unit} entfallen {shares.costsAndInterest} auf Kosten und Zinsen und {shares.principal} auf die Hauptleistung. {shares.unallocated} {unit} sind damit nicht verrechnet."

def yieldCreditRules (u : UseReview) (l : YieldLedger) (policy : CreditPolicy) : List (Branch String) :=
  let refs := [creditSource, prioritySource]
  let normal := Guard.all [l.guard u, policy.ordinaryGuard u]
  let net := l.net
  let charges := l.owedCosts + l.owedInterest
  let statutory := statutoryAllocation net charges l.owedPrincipal
  let when := tick l.accountedAt
  let ordinary :=
    [branch "1214-credit-the-net-proceeds-to-the-owed-performance" refs l.id (statutory.describe net l.currencyUnit) normal when,
     branch "1214-costs-and-interest-have-priority-in-net-proceeds" [prioritySource] l.id
       "Geschuldete Kosten und Zinsen haben Vorrang vor der Hauptleistung. Die Verteilung innerhalb dieser beiden Positionen bleibt gesondert prüfbar."
       (.all [normal, .check "Es sind Kosten, Zinsen oder beides zu entrichten" (charges > 0)]) when]
  ordinary ++ match policy with
  | .principalFirst term =>
    let different := principalFirstAllocation net charges l.owedPrincipal
    [branch "1214-valid-deviation-applies-principal-first" [variationSource] l.id
      (different.describe net l.currencyUnit) (.all [l.guard u, term.guard u]) when]
  | .otherEffectiveTerms term legalEffect =>
    [branch "1214-other-valid-deviation-controls-credit" [variationSource] l.id
      s!"Die wirksame Sonderregel bestimmt die Anrechnung. Ihre rechtlich festgestellte Wirkung lautet: {legalEffect}"
      (.all [l.guard u, term.guard u, .check "Konkrete abweichende Anrechnungswirkung ist bezeichnet" !legalEffect.isEmpty]) when]
  | _ => []

structure CustodyPerformance where
  pledge : PledgeKey
  keeper : String
  atTime : Observation := .unknown
  actuallyKeepsAsLegallyRequired : Evidence := .unknown
  deriving Repr

def custodyRules (p : PledgeAt) (keeping : Option CustodyPerformance := none) : List (Branch String) :=
  let refs := [custodySource]
  let due := p.guard refs
  let actual := match keeping with
    | some k =>
      if k.pledge != p.key || k.keeper != p.holder then
        gap "Verwahrungsbeleg für diesen Pfandgegenstand und Pfandgläubiger fehlt" refs
      else .all [compareEvents k.atTime p.atTime same "Verwahrungsbeleg betrifft genau die geprüfte Zeitmarke" refs,
        premise "Tatsächliche rechtlich geschuldete Verwahrung dieser Sache wurde für diesen Zeitpunkt festgestellt"
          k.actuallyKeepsAsLegallyRequired refs]
    | none => gap "Tatsächliche Durchführung der Verwahrung ist eigenständig festzustellen" refs
  [branch "1215-pledgee-must-keep-the-pledged-thing" refs p.pledge.context.id
    "Der Pfandgläubiger ist zur Verwahrung der bezeichneten Pfandsache verpflichtet." due (tick p.atTime),
   branch "1215-custody-performance-is-established" refs p.pledge.context.id
    "Die tatsächliche Erfüllung der Verwahrungspflicht ist zum bezeichneten Zeitpunkt gesondert festgestellt."
    (.all [due, actual]) (tick p.atTime)]

private def day (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2028 month value, 0⟩

private def happened (month : Std.Time.Month.Ordinal) (value : Std.Time.Day.Ordinal) : Observation :=
  .occurred (day month value)

private def select (rules : List (Branch String)) (id : String) : Option (Branch String) :=
  rules.find? (·.id == id)

private def supports (rules : List (Branch String)) (id : String) : Bool :=
  ((select rules id).map (·.supported)).getD false

private def refutes (rules : List (Branch String)) (id : String) : Bool :=
  ((select rules id).map (·.guard.established false)).getD false

private def openBy (rules : List (Branch String)) (id : String) : Bool :=
  ((select rules id).map (fun b => !b.supported && !(b.guard.established false))).getD false

private def disputedBy (rules : List (Branch String)) (id : String) : Bool :=
  ((select rules id).map (fun b => (b.guard.gaps).any (·.evidence == .disputed))).getD false

private def effect (rules : List (Branch String)) (id : String) : Option Tick :=
  (select rules id).bind (·.eventAt)

private def tree : Object := ⟨⟨"Obstbaum im Kübel T1", .movable⟩, none⟩
private def pledgor := "Ria"
private def pledgee := "Clara"
private def borrower := "Dana"
private def reviewed := happened 7 1
private def delivery := happened 5 3
private def ongoingMoment := day 12 20

private def pledge : PledgeCase := {
  context := ⟨"Pfand P31", tree, pledgor, pledgee, ongoingMoment, .yes,
    [⟨tree.key, day 5 3, .before, .ownership pledgor, .yes⟩,
     ⟨tree.key, day 5 3, .before, .directPossession pledgor, .yes⟩,
     ⟨tree.key, day 5 3, .atTime, .directPossession pledgee, .yes⟩]⟩
  claim := ⟨"Gesicherte Forderung F18", borrower, pledgee, .yes, .present .yes⟩
  agreement := ⟨⟨tree.key, pledgor, pledgee, happened 5 2, .yes⟩, "Gesicherte Forderung F18", .yes, .yes⟩
  route := .delivery ⟨⟨tree.key, pledgor, pledgee, delivery, .yes⟩, .pledgor, .yes, .yes⟩ }

private def security : PledgeAt := ⟨pledge, .byOwner, reviewed, pledgee, .yes⟩
private def otherKey : PledgeKey := ⟨"Pfand P41", ⟨"Mühle M", none⟩⟩

private def activation : SecuredClaimActivation := {
  pledge := pledge.context.id
  claim := pledge.claim.id
  exactClaimStillSecuredInThisReview := .yes }

private def part : ClaimPart :=
  ⟨security.key, pledge.claim.id, "Hauptbetrag", .principal, ⟨4200, "Cent"⟩, .yes, .independent .yes⟩
private def interestPart : ClaimPart := { part with id := "Zinsbetrag Mai", kind := .interest, amount := ⟨90, "Cent"⟩ }
private def penaltyPart : ClaimPart := { part with
  id := "Vertragsstrafe aus ursprünglicher Vereinbarung", kind := .contractualPenalty, amount := ⟨350, "Cent"⟩ }

private def additionalAct : LaterDebtAct :=
  ⟨security.key, pledge.claim.id, "Nachträglicher Mehrbetrag", "Nachtrag N41", happened 5 4, borrower, pledgor, .yes, .yes, .yes⟩
private def added (act : LaterDebtAct) : ClaimPart := { part with
  id := additionalAct.part, amount := ⟨300, "Cent"⟩, origin := .debtorAct act }

private def oneCost (id : String) (kind : AncillaryKind) (amount : Nat) : AncillaryCost :=
  ⟨security.key, pledgee, id, kind, ⟨amount, "Cent"⟩, happened 6 6, .yes⟩

private def reimbursement := oneCost "Erstattungsanspruch für notwendige Verwendung" .expenditureReimbursement 128
private def terminationCosts := oneCost "Belegte Kosten der Kündigung" .reimbursableTerminationCost 100
private def legalCosts := oneCost "Belegte Kosten der Rechtsverfolgung" .reimbursableEnforcementCost 190
private def saleCosts := oneCost "Angefallene Kosten des Pfandverkaufs" .pledgeSaleCost 250

private def defenceContext : DefenceContext := ⟨security, activation, pledgor, borrower, .yes, .yes⟩
private def genericDefence : Defence :=
  ⟨"Einrede E2", security.key, pledge.claim.id, .personal .yes, .noEffectiveWaiverEstablished .yes⟩
private def avoidableDebt : AvoidableDebt := ⟨"Grundgeschäft G18", pledge.claim.id, borrower, .yes, .yes⟩
private def setOffFacts : SetOff.Facts := {
  id := "Aufrechnungslage F18/G12"
  description := "Die Pfandgläubigerin könnte mit der gesicherten Leistung gegen die Leistung des Schuldners aufrechnen."
  current := {
    claims := ⟨⟨pledge.claim.id, "Zahlung", "4200 Cent", borrower, pledgee⟩,
      ⟨"Gegenforderung G12", "Zahlung", "1700 Cent", pledgee, borrower⟩⟩
    atTime := (tick reviewed).getD 0
    activeExists := .yes
    passiveExists := .yes
    sameKind := .yes
    mayDemandActiveApartFromDefenses := .yes
    mayDischargePassive := .yes
    otherDefenseOnActive := .no
    activeTimeBarred := .no
    externalRestrictionsCleared := .yes }
  asOf := (ongoingMoment.tick?).getD 0
  pinnedApplies := .yes }
private def counterclaim : DebtorCounterclaim := ⟨setOffFacts, happened 6 29, .yes⟩
private def waived : WaiverAct := ⟨security.key, pledge.claim.id, genericDefence.id, borrower, pledgor,
  happened 6 14, .yes, .yes, .yes⟩
private def death : HeirLimitation := ⟨pledge.claim.id, "Verstorbener Paul", borrower, happened 6 13, .yes, .yes⟩

private def fruit : SeparatedProduce := ⟨security.key, ⟨"Abgetrennter Apfel AP1", .movable⟩, reviewed, .yes, .yes⟩
private def anotherFruit : SeparatedProduce := { fruit with sourcePledge := otherKey }
private def fruitUse : UseKey := ⟨security.key, pledgee, "Fruchtbezug FZ1", .fruit⟩
private def rideUse : UseKey := ⟨security.key, pledgee, "Gebrauchsvorteil des Kübels", .advantageOfUse⟩
private def soleHandover : SolePossessionDelivery := ⟨security.key, pledgee, delivery, .yes, .yes, .yes, .unknown⟩
private def expression (use : UseKey) : UseAgreement := ⟨use.pledge, use.holder, "Nutzungsabrede NA1", happened 5 2, .yes, .yes⟩
private def useByAgreement : UseReview := {
  security, request := fruitUse, legallyHasThisBenefitKind := .yes, independentEndOfAnyPermissionExcluded := .yes
  express := some (expression fruitUse), doubtRouteExcluded := .yes }
private def useInDoubt : UseReview := { useByAgreement with
  express := none, inDoubt := some soleHandover, agreementRouteExcluded := .yes, doubtRouteExcluded := .unknown }
private def limitedUse : UseReview := { useInDoubt with request := rideUse }
private def noUse : UseReview := { useByAgreement with express := none, agreementRouteExcluded := .yes }
private def varied : DeviatingTerm := ⟨fruitUse, "Abweichende Klausel AK1", happened 5 2, .yes⟩
private def futureTerm : DeviatingTerm := { varied with agreed := happened 7 5 }
private def otherTerm : DeviatingTerm := { varied with use := { fruitUse with pledge := otherKey } }
private def statutoryDuties : DutyPolicies := ⟨.ordinary .yes, .ordinary .yes⟩
private def yieldLedger : YieldLedger :=
  ⟨fruitUse, "Ertragsabrechnung E1", pledge.claim.id, reviewed, "Cent", 1200, 300, 450, 200, 1250, .yes, .yes, .yes⟩
private def custodyRecord : CustodyPerformance := ⟨security.key, pledgee, reviewed, .yes⟩

private def claimBranch := "1210-pledge-covers-identified-claim-part"
private def blockedBranch := "1210-nonowner-debtors-later-act-does-not-extend-pledge"
private def defenceBranch := "1211-pledgor-may-raise-the-identified-defence"
private def waiverBranch := "1211-distinct-pledgor-keeps-the-defence-after-debtors-waiver"
private def heirBranch := "1211-cannot-rely-on-limited-heir-liability"
private def useBranch := "1213-pledgee-may-take-benefits-by-effective-terms"
private def doubtBranch := "1213-doubt-rule-supports-fruit-entitlement-after-sole-possession-delivery"
private def obtainBranch := "1214-pledgee-must-obtain"
private def accountBranch := "1214-pledgee-must-account"
private def creditBranch := "1214-credit-the-net-proceeds-to-the-owed-performance"
private def priorityBranch := "1214-costs-and-interest-have-priority-in-net-proceeds"
private def varianceBranch := "1214-valid-deviation-applies-principal-first"
private def custodyBranch := "1215-pledgee-must-keep-the-pledged-thing"
private def keptBranch := "1215-custody-performance-is-established"

private def futurePledge := { pledge with
  claim := { pledge.claim with kind := MovablePledges.SecuredClaimKind.future .yes } }
private def securityForFutureClaim := { security with pledge := futurePledge }
private def futureActivation : SecuredClaimActivation := { activation with
  becameSecuredDebt := happened 8 3, actualQualifyingDebtLegallyArises := .yes }

private def otherPossession : SolePossessionDelivery := { soleHandover with givesSolePossessionInThisProcess := .no }
private def unknownFruitBearing : SolePossessionDelivery := { soleHandover with thingNaturallyProducesFruit := .unknown }
private def contestedClause : UseReview := { useInDoubt with
  express := some { expression fruitUse with coversSpecificBenefit := .no } }
private def unclearWaiver : Defence := { genericDefence with waiver := .acted { waived with claim := "Andere Schuld" } }
private def expiredAvoidance : Defence := { genericDefence with
  kind := .avoidance { avoidableDebt with stillLegallyAvoidableByDebtor := .no } }
private def immatureCounterclaim : Defence := { genericDefence with
  kind := .setOff { counterclaim with dueSince := happened 7 6, isLegallyDueAtReview := .no } }
private def counterclaimMaturityOpen : Defence := { genericDefence with
  kind := .setOff { counterclaim with dueSince := .unknown, isLegallyDueAtReview := .unknown } }
private def exactMaturityDateOpen : Defence := { genericDefence with
  kind := .setOff { counterclaim with dueSince := .unknown } }
private def waiverByPledgorDebtor : Defence := { genericDefence with
  waiver := .acted { waived with byDebtor := pledgor, pledgorAtWaiver := pledgor } }
private def waivedBeforePledge : Defence := { genericDefence with
  waiver := .acted { waived with date := happened 5 1, protectedPledgorPositionAtWaiver := .no } }

private def scenario (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"PI-" ++ id, description, findings, ongoingMoment.tick?, [], issues⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem claimLiabilityDependsOnTheExactAmountAndTheHistoricalDebtorTransaction :
    supports (claimScopeRules security activation part) claimBranch = true ∧
    supports (claimScopeRules security activation interestPart) claimBranch = true ∧
    supports (claimScopeRules security activation penaltyPart) claimBranch = true ∧
    supports (claimScopeRules security activation (added additionalAct)) blockedBranch = true ∧
    refutes (claimScopeRules security activation (added additionalAct)) claimBranch = true ∧
    supports (claimScopeRules security activation (added { additionalAct with ownerAtAct := borrower })) claimBranch = true ∧
    supports (claimScopeRules security activation (added { additionalAct with when := happened 5 1 })) claimBranch = true ∧
    openBy (claimScopeRules security activation (added { additionalAct with ownershipAtActEstablished := .unknown })) claimBranch = true ∧
    openBy (claimScopeRules security activation (added { additionalAct with pledge := otherKey })) claimBranch = true ∧
    refutes (claimScopeRules securityForFutureClaim futureActivation part) claimBranch = true := by decide

set_option maxRecDepth 8192 in
theorem onlyTheIdentifiedReimbursableAncillaryAmountsAttach :
    (ancillaryCostRule security reimbursement).supported = true ∧
    (ancillaryCostRule security terminationCosts).supported = true ∧
    (ancillaryCostRule security legalCosts).supported = true ∧
    (ancillaryCostRule security saleCosts).supported = true ∧
    (ancillaryCostRule security { reimbursement with qualifiesAndIsOwedForThisPledge := .no }).guard.established false = true ∧
    (ancillaryCostRule security { reimbursement with pledge := otherKey }).guard.established false = true ∧
    openBy [ancillaryCostRule security { reimbursement with qualifiesAndIsOwedForThisPledge := .unknown }]
      "1210-pledge-covers-the-qualified-ancillary-cost" = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem debtorDefenceAndTwoSuretyDefencesHaveDifferentRequirements :
    supports (defenceRules defenceContext genericDefence) defenceBranch = true ∧
    supports (defenceRules defenceContext { genericDefence with kind := .avoidance avoidableDebt }) defenceBranch = true ∧
    refutes (defenceRules defenceContext expiredAvoidance) defenceBranch = true ∧
    supports (defenceRules defenceContext { genericDefence with kind := .setOff counterclaim }) defenceBranch = true ∧
    refutes (defenceRules defenceContext immatureCounterclaim) defenceBranch = true ∧
    openBy (defenceRules defenceContext counterclaimMaturityOpen) defenceBranch = true ∧
    supports (defenceRules defenceContext exactMaturityDateOpen) defenceBranch = true ∧
    refutes (defenceRules defenceContext { genericDefence with kind := .outsideSection770 }) defenceBranch = true := by decide

set_option maxRecDepth 8192 in
theorem heirLimitAndPersonalWaiverDoNotRemoveOtherDefences :
    supports (defenceRules defenceContext { genericDefence with kind := .heirLimitedLiability death }) heirBranch = true ∧
    refutes (defenceRules defenceContext { genericDefence with kind := .heirLimitedLiability death }) defenceBranch = true ∧
    supports (defenceRules defenceContext { genericDefence with waiver := .acted waived }) waiverBranch = true ∧
    supports (defenceRules defenceContext { genericDefence with waiver := .acted waived }) defenceBranch = true ∧
    refutes (defenceRules defenceContext waiverByPledgorDebtor) waiverBranch = true ∧
    refutes (defenceRules defenceContext waivedBeforePledge) waiverBranch = true ∧
    refutes (defenceRules defenceContext waivedBeforePledge) defenceBranch = true ∧
    openBy (defenceRules defenceContext unclearWaiver) defenceBranch = true := by decide

set_option maxRecDepth 8192 in
theorem separateProduceTakesThePledgeOnlyAtTheMatchingSeparation :
    (separatedProduceRule security fruit).supported = true ∧
    (separatedProduceRule security fruit).eventAt = tick reviewed ∧
    (separatedProduceRule security anotherFruit).guard.established false = true ∧
    (separatedProduceRule security { fruit with separation := happened 5 1 }).guard.established false = true ∧
    (separatedProduceRule { security with atTime := happened 5 1 } { fruit with separation := happened 5 1 }).guard.established false = true ∧
    (separatedProduceRule security { fruit with actuallySeparatedFromThatThing := .no }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
theorem genuineDoubtAfterSolePossessionGivesOnlyTheFruitEntitlement :
    supports (benefitRules useByAgreement) useBranch = true ∧
    supports (benefitRules useInDoubt) doubtBranch = true ∧
    refutes (benefitRules limitedUse) doubtBranch = true ∧
    refutes (benefitRules { useInDoubt with inDoubt := some otherPossession }) doubtBranch = true ∧
    openBy (benefitRules { useInDoubt with inDoubt := some unknownFruitBearing }) doubtBranch = true ∧
    disputedBy (benefitRules contestedClause) doubtBranch = true ∧
    supports (benefitRules { useByAgreement with request := rideUse, express := some (expression rideUse) }) useBranch = true := by decide

theorem statutoryAllocationConservesAndHonorsPriority (net charges principal : Nat) :
    let shares := statutoryAllocation net charges principal
    shares.costsAndInterest + shares.principal + shares.unallocated = net ∧
      shares.costsAndInterest ≤ charges ∧ shares.principal ≤ principal ∧
      (0 < shares.principal → shares.costsAndInterest = charges) := by
  dsimp [statutoryAllocation]
  have chargeLeft := Nat.min_le_left net charges
  have chargeRight := Nat.min_le_right net charges
  have principalLeft := Nat.min_le_left (net - min net charges) principal
  have principalRight := Nat.min_le_right (net - min net charges) principal
  refine ⟨?_, chargeRight, principalRight, ?_⟩
  · omega
  · intro principalPositive
    by_cases chargesFit : charges ≤ net
    · exact Nat.min_eq_right chargesFit
    · have netLeCharges : net ≤ charges := by omega
      have allNetUsed := Nat.min_eq_left netLeCharges
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem dutiesAndCreditSeparateTheRightFromPerformanceAndValidDeviations :
    supports (yieldDutyRules useInDoubt statutoryDuties) obtainBranch = true ∧
    supports (yieldDutyRules useInDoubt statutoryDuties) accountBranch = true ∧
    refutes (yieldDutyRules noUse statutoryDuties) obtainBranch = true ∧
    openBy (yieldDutyRules { noUse with agreementRouteExcluded := .unknown } statutoryDuties) obtainBranch = true ∧
    supports (yieldCreditRules useInDoubt yieldLedger (.ordinary .yes)) creditBranch = true ∧
    supports (yieldCreditRules useInDoubt yieldLedger (.ordinary .yes)) priorityBranch = true ∧
    openBy (yieldCreditRules useInDoubt { yieldLedger with owedAmountsInThisUnit := .unknown } (.ordinary .yes)) creditBranch = true ∧
    refutes (yieldCreditRules useInDoubt { yieldLedger with realizedInThisUse := .no } (.ordinary .yes)) creditBranch = true ∧
    supports (yieldCreditRules useInDoubt yieldLedger (.principalFirst varied)) varianceBranch = true ∧
    refutes (yieldCreditRules useInDoubt yieldLedger (.principalFirst varied)) creditBranch = true ∧
    supports (yieldCreditRules useInDoubt yieldLedger (.principalFirst futureTerm)) creditBranch = true ∧
    openBy (yieldCreditRules useInDoubt yieldLedger (.principalFirst otherTerm)) creditBranch = true ∧
    statutoryAllocation 900 650 1250 = ⟨650, 250, 0⟩ ∧
    principalFirstAllocation 900 650 1250 = ⟨0, 900, 0⟩ ∧
    statutoryAllocation 900 50 400 = ⟨50, 400, 450⟩ := by decide

set_option maxRecDepth 8192 in
theorem custodyDutyDoesNotRequireProfitsOrProvePerformance :
    supports (custodyRules security) custodyBranch = true ∧
    openBy (custodyRules security) keptBranch = true ∧
    supports (custodyRules security (some custodyRecord)) keptBranch = true ∧
    supports (custodyRules securityForFutureClaim) custodyBranch = true ∧
    refutes (custodyRules { security with atTime := happened 5 1 }) custodyBranch = true ∧
    openBy (custodyRules security (some { custodyRecord with pledge := otherKey })) keptBranch = true := by decide

private def dutiesAndCredit (u : UseReview) (l : YieldLedger) (policy : CreditPolicy) : List (Branch String) :=
  yieldDutyRules u statutoryDuties ++ yieldCreditRules u l policy

private def claims : List PackageCase := [
  scenario "1210-CURRENT-CLAIM-INTEREST-PENALTY" "Für die konkret gesicherte Forderung sind Hauptbetrag, Zinsen und Vertragsstrafe im derzeitigen persönlichen Bestand belegt."
    (([part, interestPart, penaltyPart]).flatMap (claimScopeRules security activation)),
  scenario "1210-LATER-ACT-BY-NONOWNER-DEBTOR" "Dana vergrößert die persönliche Forderung nach Verpfändung. Ria ist beim Nachtrag Eigentümerin der Pfandsache."
    (claimScopeRules security activation (added additionalAct)),
  scenario "1210-LATER-ACT-BY-OWNER-DEBTOR" "Die persönliche Schuldnerin Dana ist beim Nachtrag Eigentümerin. Die spezielle Haftungssperre für die fremde Sache greift in dieser Akte nicht."
    (claimScopeRules security activation (added { additionalAct with ownerAtAct := borrower })),
  scenario "1210-TRANSACTION-BEFORE-CREATION" "Der Nachtrag ist schon vor dem Vollzug der Verpfändung belegt. Der später zu beurteilende Forderungsbestand umfasst ihn."
    (claimScopeRules security activation (added { additionalAct with when := happened 5 1 })),
  scenario "1210-HISTORICAL-OWNERSHIP-OPEN" "Der zeitlich spätere Nachtrag ist belegt. Wer genau beim Nachtrag Eigentümer war, ist ungeklärt."
    (claimScopeRules security activation (added { additionalAct with ownershipAtActEstablished := .unknown })),
  scenario "1210-NO-TRANSFER-OF-EVIDENCE-FROM-OTHER-PLEDGE" "Zum selben behaupteten Mehrbetrag liegt für eine andere Verpfändung ein Rechtsgeschäftsbefund vor."
    (claimScopeRules security activation (added { additionalAct with pledge := otherKey })),
  scenario "1210-UNREALIZED-FUTURE-CLAIM-AT-REFERENCE-TIME" "Bei der geprüften Zeitmarke ist die für das Pfandrecht konkret maßgebliche künftige Forderung noch nicht entstanden."
    (claimScopeRules securityForFutureClaim futureActivation part),
  scenario "1210-ALL-FOUR-QUALIFIED-ANCILLARY-COSTS" "Ersatzanspruch für notwendige Verwendungen, ersetzbare Kündigungs- und Verfolgungskosten sowie angefallene Pfandverkaufskosten sind gesondert belegt."
    ([reimbursement, terminationCosts, legalCosts, saleCosts].map (ancillaryCostRule security)),
  scenario "1210-EXPENSE-REIMBURSEMENT-OPEN" "Eine Ausgabe ist belegt. Ob sie einen gegenwärtigen Ersatzanspruch des Pfandgläubigers nach den einschlägigen Regeln trägt, bleibt offen."
    [ancillaryCostRule security { reimbursement with qualifiesAndIsOwedForThisPledge := .unknown }]
    ["Der Rückgriff auf § 1216 und die Regeln der Geschäftsführung ohne Auftrag ist eine rechtliche Eingabe zur Kostenart."],
  scenario "1210-ANCILLARY-ALREADY-REFUTED" "Bei einer Ausgabe ist für genau diese Bestellung ausdrücklich festgestellt, dass kein Erstattungsanspruch daraus besteht."
    [ancillaryCostRule security { reimbursement with qualifiesAndIsOwedForThisPledge := .no }],
  scenario "1210-ANCILLARY-FOR-DIFFERENT-THING" "Die Kosten sind festgestellt, gehören aber zu einer anderen Pfandsache und Bestellung."
    [ancillaryCostRule security { reimbursement with pledge := otherKey }]]

private def defences : List PackageCase := [
  scenario "1211-PERSONAL-DEBTORS-DEFENCE" "Eine dem persönlichen Schuldner gegen die gesicherte Forderung zustehende Einrede ist festgestellt, ein Verzicht ist ausgeschlossen."
    (defenceRules defenceContext genericDefence),
  scenario "1211-SURETY-AVOIDANCE-RIGHT" "Das Anfechtungsrecht bezüglich des Grundgeschäfts steht dem persönlichen Schuldner im relevanten Zeitpunkt noch zu."
    (defenceRules defenceContext { genericDefence with kind := .avoidance avoidableDebt }),
  scenario "1211-SURETY-AVOIDANCE-RIGHT-NO-LONGER-AVAILABLE" "Dasselbe Grundgeschäft fällt in den Prüfungsrahmen, ein Anfechtungsrecht besteht zu dieser Zeit aber nicht mehr."
    (defenceRules defenceContext expiredAvoidance),
  scenario "1211-SURETY-SETOFF-AND-MATURE-COUNTERCLAIM" "Die Pfandgläubigerin könnte aufrechnen. Die gerade dem persönlichen Schuldner zustehende Gegenforderung ist fällig."
    (defenceRules defenceContext { genericDefence with kind := .setOff counterclaim }),
  scenario "1211-SETOFF-MERE-DISCHARGEABILITY-NOT-ENOUGH" "Obwohl die Pfandgläubigerin die Gegenleistung bewirken könnte, tritt deren Fälligkeit erst nach dem Bezugszeitpunkt ein."
    (defenceRules defenceContext immatureCounterclaim),
  scenario "1211-SETOFF-COUNTERCLAIM-MATURITY-OPEN" "Die Aufrechnungslage kann im Übrigen geprüft werden. Der Eintritt der Fälligkeit der Gegenforderung ist ungeklärt."
    (defenceRules defenceContext counterclaimMaturityOpen),
  scenario "1211-SETOFF-KNOWN-MATURITY-ON-REFERENCE-DAY" "Am Bezugszeitpunkt ist die Schuldnerforderung rechtlich fällig. Der genaue frühere Eintritt der Fälligkeit ist ungeklärt."
    (defenceRules defenceContext exactMaturityDateOpen),
  scenario "1211-SURETY-ROUTE-OUTSIDE-770" "Als Einrede ist allein ein anderer, von § 770 nicht erfasster bürgschaftsrechtlicher Grund vorgebracht."
    (defenceRules defenceContext { genericDefence with kind := .outsideSection770 }),
  scenario "1211-LIMITED-HEIR-LIABILITY" "Der persönliche Schuldner ist Erbe. Seine beschränkte Haftung für genau diese Schuld ist festgestellt."
    (defenceRules defenceContext { genericDefence with kind := .heirLimitedLiability death }),
  scenario "1211-DISTINCT-PLEDGOR-KEEPS-DEFENCE" "Dana hat wirksam auf genau die Einrede verzichtet. Ria war vom persönlichen Schuldner verschieden und ist weiter Verpfänderin."
    (defenceRules defenceContext { genericDefence with waiver := .acted waived }),
  scenario "1211-WAIVER-WHEN-ROLES-WERE-HELD-BY-ONE-PERSON" "Beim konkret bezeichneten Verzicht lagen die Verpfänderstellung und die persönliche Schuld bei Ria. Die heutige Schuldnerrolle ist zeitlich getrennt."
    (defenceRules defenceContext waiverByPledgorDebtor),
  scenario "1211-WAIVER-BEFORE-PLEDGE" "Dana hat wirksam auf die Einrede verzichtet, bevor Ria die Verpfänderstellung erlangt hat."
    (defenceRules defenceContext waivedBeforePledge),
  scenario "1211-WAIVER-OF-DIFFERENT-CLAIM" "Es liegt nur ein Verzichtsdokument zu einer anderen Forderung vor."
    (defenceRules defenceContext unclearWaiver)]

private def produceAndUses : List PackageCase := [
  scenario "1212-PRODUCE-DETACHED-DURING-PLEDGE" "Der konkret bezeichnete Apfel wird von dem verpfändeten Baum getrennt, als die belegte Pfandposition besteht."
    [separatedProduceRule security fruit],
  scenario "1212-OTHER-SOURCE-OF-PRODUCE" "Das Erzeugnis wurde abgetrennt, stammt aber aus einer anderen Pfandsache."
    [separatedProduceRule security anotherFruit],
  scenario "1212-SEPARATION-BEFORE-ESTABLISHMENT" "Das Erzeugnis ist bereits vor der vollzogenen Pfandbestellung abgetrennt."
    [separatedProduceRule { security with atTime := happened 5 1 } { fruit with separation := happened 5 1 }],
  scenario "1212-NO-SEPARATED-PRODUCE" "Eine Frucht ist vorhanden und bleibt nach den ausdrücklichen Belegen mit der Pfandsache verbunden."
    [separatedProduceRule security { fruit with actuallySeparatedFromThatThing := .no }],
  scenario "1213-EFFECTIVE-FRUIT-AGREEMENT" "Die Parteien haben den Fruchtbezug für die konkrete Bestellung wirksam vereinbart."
    (benefitRules useByAgreement),
  scenario "1213-AGREEMENT-COVERS-DIFFERENT-BENEFIT" "Die konkrete Abrede erfasst einen rechtlich eingeordneten Gebrauchsvorteil."
    (benefitRules { useByAgreement with request := rideUse, express := some (expression rideUse) }),
  scenario "1213-DOUBT-AND-DELIVERY-INTO-SOLE-POSSESSION" "Der von Natur fruchttragende Baum wird der Pfandgläubigerin zum Alleinbesitz übergeben. Hinsichtlich des Fruchtbezugs verbleibt rechtlich ein Auslegungszweifel."
    (benefitRules useInDoubt),
  scenario "1213-DOUBT-DOES-NOT-EXTEND-TO-MERE-USE" "Die vorliegenden Umstände der Übergabe entsprechen der Zweifelsregel zum Fruchtbezug. Der jetzt beanspruchte Gebrauchsvorteil ist keine Frucht."
    (benefitRules limitedUse),
  scenario "1213-JOINT-POSSESSION-IS-INSUFFICIENT" "Die Übergabe verschafft der Pfandgläubigerin ausdrücklich nur Mitbesitz. Eine eigenständige Abrede über diese Nutzung ist ausgeschlossen."
    (benefitRules { useInDoubt with inDoubt := some otherPossession }),
  scenario "1213-NATURAL-FRUIT-BEARING-OPEN" "Die Übergabe in Alleinbesitz ist belegt. Ob es eine von Natur fruchttragende Sache ist, bleibt offen."
    (benefitRules { useInDoubt with inDoubt := some unknownFruitBearing }),
  scenario "1213-CLEAR-TERM-AND-DOUBT-DISPUTED" "Bei identischem Fruchtbezug wird einerseits eine eindeutige entgegenstehende Abrede und andererseits ein fortbestehender Auslegungszweifel behauptet."
    (benefitRules contestedClause)]

private def dutiesAndCare : List PackageCase := [
  scenario "1214-FRUIT-RIGHT-REQUIRES-OBTAINING-AND-ACCOUNTING" "Der Fruchtbezug aus der Bestellung ist belegt. Die gesetzlichen Pflichten bestehen unabhängig von einem tatsächlichen bisherigen Ertrag."
    (yieldDutyRules useInDoubt statutoryDuties),
  scenario "1214-NO-YIELD-RIGHT-NO-STATUTORY-YIELD-DUTIES" "Eine Nutzungsbefugnis ist in der vollständigen Fallakte auf beiden geprüften Wegen ausgeschlossen. Die eigenständige Verwahrungspflicht bleibt anwendbar."
    (yieldDutyRules noUse statutoryDuties ++ custodyRules security),
  scenario "1214-PRIORITY-OF-COSTS-AND-INTEREST" "1200 Cent Bruttoertrag und 300 Cent abziehbare Gewinnungskosten führen zum Reinertrag von 900 Cent. Fälligkeit und Anrechenbarkeit der bezifferten Kosten, Zinsen und Hauptleistung sind belegt."
    (dutiesAndCredit useInDoubt yieldLedger (.ordinary .yes))
    ["Im Kosten- und Zinsblock trifft § 1214 allein keine Einzelzuweisung. Eine mögliche Anwendung des § 367 ist gesondert zu prüfen."],
  scenario "1214-NO-PRIORITY-WITHOUT-OWED-COSTS-OR-INTEREST" "Die festgestellten zur Anrechnung verfügbaren Kosten und Zinsen betragen null."
    (yieldCreditRules useInDoubt { yieldLedger with owedCosts := 0, owedInterest := 0 } (.ordinary .yes)),
  scenario "1214-SURPLUS-REMAINS-UNALLOCATED-BY-THIS-RULE" "Bei einem Reinertrag von 900 Cent stehen nur 50 Cent Kosten und Zinsen und 400 Cent Hauptleistung zur Anrechnung."
    (yieldCreditRules useInDoubt { yieldLedger with owedCosts := 40, owedInterest := 10, owedPrincipal := 400 } (.ordinary .yes))
    ["Über Auszahlung, Eigentum oder weiteren Rechtsgrund eines verbleibenden Überschusses wird in dieser Abrechnung nicht entschieden."],
  scenario "1214-UNREALIZED-PROCEEDS-NO-CREDIT" "Fruchtbezug und Pflichten bestehen. Der Ertrag wurde nach den Fallbelegen noch nicht erzielt."
    (dutiesAndCredit useInDoubt { yieldLedger with realizedInThisUse := .no } (.ordinary .yes)),
  scenario "1214-CHARGE-AMOUNTS-OPEN" "Ertrag und Aufwendungen sind bekannt. Welche der Ausgaben im maßgeblichen Verhältnis anrechenbar geschuldet sind, bleibt offen."
    (dutiesAndCredit useInDoubt { yieldLedger with owedAmountsInThisUnit := .unknown } (.ordinary .yes)),
  scenario "1214-EFFECTIVE-AGREEMENT-APPLIES-PRINCIPAL-FIRST" "Eine für denselben Ertrag wirksame Bestimmung sieht die Anrechnung des Reinertrags zuerst auf die Hauptleistung vor."
    (yieldCreditRules useInDoubt yieldLedger (.principalFirst varied)),
  scenario "1214-LATER-TERM-DOES-NOT-CHANGE-EARLIER-CREDIT" "Die ausdrücklich zeitlich erst spätere abweichende Bestimmung galt bei der Abrechnung noch nicht."
    (yieldCreditRules useInDoubt yieldLedger (.principalFirst futureTerm)),
  scenario "1214-OTHER-PLEDGES-TERMS-LEAVE-THIS-RULE-OPEN" "Eine Abweichung ist allein bei einem anderen Pfandrecht belegt. Ob die gesetzliche Regel für diese Abrechnung unverändert gilt, bleibt offen."
    (yieldCreditRules useInDoubt yieldLedger (.principalFirst otherTerm)),
  scenario "1214-EFFECTIVE-DETAILED-DUTY-TERMS" "Zum selben Fruchtbezug sind abweichende Pflichten wirksam vereinbart. Für die Abrechnung gilt die konkret belegte andere Regelung."
    (yieldDutyRules useInDoubt { statutoryDuties with accounting := .modified varied "Abrechnung jeweils nach dem belegten Erntetermin" } ++
      yieldCreditRules useInDoubt yieldLedger (.otherEffectiveTerms varied "Zurechnung erfolgt nach dem wirksam festgelegten Abrechnungsplan")),
  scenario "1215-DUTY-WITH-ACTUAL-KEEPING-OPEN" "Die konkrete Pfandbestellung und Pfandgläubigerstellung sind belegt. Ob die Pfandsache ordnungsgemäß verwahrt wird, bleibt offen."
    (custodyRules security)
    ["Eine Pflicht zur Anzeige drohenden Verderbs nach § 1218 Abs. 2 wird gesondert geprüft."],
  scenario "1215-ACTUAL-CUSTODY-SEPARATELY-ESTABLISHED" "Rechtlich geschuldete Verwahrung und ihre tatsächliche Durchführung sind für dieselbe Zeit und Sache festgestellt."
    (custodyRules security (some custodyRecord)),
  scenario "1215-KEEPING-FOR-A-FUTURE-CLAIM" "Der Besitzvollzug und die bereits rechtlich geschuldete Pfandverwahrung sind festgestellt. Die künftige Forderung ist zur gewählten Zeit noch nicht entstanden."
    (custodyRules securityForFutureClaim ++ claimScopeRules securityForFutureClaim futureActivation part),
  scenario "1215-WRONG-THING-IN-CUSTODY-RECORD" "Der vorgelegte Verwahrungsbeleg bezieht sich auf eine andere Sache und ein anderes Pfandrecht."
    (custodyRules security (some { custodyRecord with pledge := otherKey }))]

def package : Package :=
  ⟨"pledge-incidents-and-care", "Pfandhaftung, Einreden, Nutzungen und Verwahrung nach §§ 1210–1215 BGB",
    claims ++ defences ++ produceAndUses ++ dutiesAndCare⟩

end GermanLegalLean.BGB.PledgeIncidentsAndCare
