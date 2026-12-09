import GermanLegalLean.Statutes.BGB.PledgeReturnAndClaims

namespace GermanLegalLean.BGB.OrdinaryPledgeSaleAuthority

open AvoidanceGrounds (Moment Observation)
open PledgeIncidentsAndCare (PledgeAt PledgeKey)
open MortgageEstablishmentAndScope (Money)
open MovablePledges (SecuredClaimActivation)
open PledgeReturnAndClaims (MultiplePledge PledgedMember)

abbrev saleMeansSource := "bgb.1228.1.1.satisfaction-from-pledge-by-sale"
abbrev maturitySource := "bgb.1228.2.1.sale-if-claim-mature-in-whole-or-in-part"
abbrev monetarySource := "bgb.1228.2.2.nonmonetary-debt-must-convert-to-money"
abbrev forfeitureSource := "bgb.1229.1.pre-authority-forfeiture-agreement-void"
abbrev choiceSource := "bgb.1230.1.creditor-may-select-pledges-for-sale"
abbrev differentSelectionSource := "bgb.1230.1.different-selection-rules-qualify-discretion"
abbrev necessarySource := "bgb.1230.2.only-as-many-pledges-as-necessary-for-satisfaction"
abbrev producePledgeSource := "bgb.1231.1.creditor-without-sole-possession-may-demand-delivery"
abbrev commonCustodianSource := "bgb.1231.2.pledger-may-demand-delivery-to-joint-custodian-instead"
abbrev custodianCommitmentSource := "bgb.1231.2.custodian-commits-to-availability-for-sale-at-delivery"
abbrev noDeliveryToJuniorSource := "bgb.1232.1.senior-need-not-deliver-to-junior-for-sale"
abbrev noObjectionSource := "bgb.1232.2.senior-out-of-possession-and-not-selling-cannot-object"

private def premise (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := premise label .unknown refs
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?
private def before (a b : Moment) : Bool := a.noLaterThan b && !b.noLaterThan a
private def same (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

private def ordered (x y : Observation) (rel : Moment → Moment → Bool) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b => .check label (rel a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (eventAt : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then eventAt else none⟩

structure ConversionToMoney where
  pledge : PledgeKey
  earlierClaim : String
  monetaryClaim : String
  conversion : Observation
  formerlyNonMonetary : Evidence := .unknown
  monetaryClaimContinuesUnderThisSecurity : Evidence := .unknown
  preconversionMaturityLegallyCarriesOver : Evidence := .unknown
  deriving Repr

inductive ClaimForm where
  | originallyForMoney (verifiedForThisClaim : Evidence)
  | convertedToMoney (witness : ConversionToMoney)
  | remainsNonMonetary (verifiedForThisClaim : Evidence)
  | unknown | disputed
  deriving Repr

inductive DueExtent where
  | full | part | notDue | unknown | disputed
  deriving Repr

structure MatureClaim where
  securedClaim : String
  particularMoneyClaim : String
  extent : DueExtent
  outstandingDue : Money
  dueSince : Observation := .unknown
  provenAtThisReferenceTime : Evidence := .unknown
  deriving Repr

structure SaleAuthority where
  security : PledgeAt
  activation : SecuredClaimActivation
  form : ClaimForm
  maturity : MatureClaim
  deriving Repr

def SaleAuthority.asOf (f : SaleAuthority) : Moment := f.security.pledge.context.asOf

def SaleAuthority.claim (f : SaleAuthority) : String := f.security.pledge.claim.id

private def SaleAuthority.monetary (f : SaleAuthority) : Guard :=
  let refs := [monetarySource]
  match f.form with
  | .originallyForMoney verified => .all [
      .check "Die konkret bezeichnete fällige Forderung ist die von Anfang an in Geld geschuldete Sicherungsforderung"
        (f.maturity.particularMoneyClaim == f.claim),
      premise "Die von Anfang an bestehende Forderung ist in Geld geschuldet" verified refs]
  | .convertedToMoney c =>
    if c.pledge != f.security.key || c.earlierClaim != f.claim || c.monetaryClaim != f.maturity.particularMoneyClaim then
      gap "Umwandlung muss dieselbe gesicherte Forderung und genau die fällige Geldforderung betreffen" refs
    else .all [.check "Die fortgesetzte Geldforderung ist konkret bezeichnet" !c.monetaryClaim.isEmpty,
      ordered c.conversion f.security.atTime Moment.noLaterThan "Die Umwandlung ist zur Prüfung der Verkaufsberechtigung bereits eingetreten" refs,
      premise "Die Forderung lautete vor der bezeichneten Umwandlung auf einen nicht in Geld bestehenden Gegenstand"
        c.formerlyNonMonetary refs,
      premise "Die konkrete Geldforderung ist wirksam durch die Umwandlung entstanden und noch durch dieses Pfand gesichert"
        c.monetaryClaimContinuesUnderThisSecurity refs,
      match c.conversion, f.maturity.dueSince with
      | .occurred converted, .occurred due =>
        if before due converted then
          premise "Die frühere Fälligkeit der umgewandelten Forderung gilt für die Verkaufsprüfung rechtlich auch beim Geldsurrogat"
            c.preconversionMaturityLegallyCarriesOver refs
        else .top
      | _, _ => gap "Die maßgebliche Fälligkeit muss dem Umwandlungsvorgang zeitlich zugeordnet sein" refs]
  | .remainsNonMonetary checked => .all [.deny (premise "Die gesicherte Forderung besteht weiterhin als Forderung auf einen nicht in Geld bestehenden Gegenstand" checked refs),
      gap "Wirksame Umwandlung genau dieser Forderung in eine Geldforderung" refs]
  | .unknown => gap "Geldforderung oder wirksame Umwandlung der gesicherten Forderung" refs
  | .disputed => premise "Geldcharakter oder Umwandlung der gesicherten Forderung sind streitig" .disputed refs

private def SaleAuthority.due (f : SaleAuthority) : Guard :=
  let refs := [maturitySource]
  .all [.check "Fällige Leistung ist genau der gesicherten Forderung und der bezeichneten Geldforderung zugeordnet"
      (f.maturity.securedClaim == f.claim && !f.maturity.particularMoneyClaim.isEmpty),
    match f.maturity.extent with
    | .full | .part => .all [.check "Der noch nicht befriedigte fällige Anteil ist positiv beziffert" f.maturity.outstandingDue.positive,
        f.maturity.dueSince.seen f.asOf "Befund über den Eintritt der Fälligkeit der bezeichneten Forderung" refs,
        ordered f.maturity.dueSince f.security.atTime Moment.noLaterThan "Der konkret festgestellte Teilbetrag ist beim Verkaufszeitpunkt fällig" refs,
        premise "Die Fälligkeit besteht in diesem konkreten Umfang zur maßgeblichen Zeitmarke" f.maturity.provenAtThisReferenceTime refs]
    | .notDue => .bottom
    | .unknown => gap "Fälligkeit der Forderung im Ganzen oder zu einem Teil" refs
    | .disputed => premise "Fälligkeit der konkret gesicherten Forderung ist streitig" .disputed refs]

def SaleAuthority.guard (f : SaleAuthority) : Guard :=
  let refs := [maturitySource, monetarySource]
  .all [f.security.secures f.activation refs, f.due, f.monetary]

def saleAuthorityRules (f : SaleAuthority) : List (Branch String) :=
  let t := tick f.security.atTime
  let af := f.security.key.id
  [branch "1228-satisfaction-from-pledge-proceeds-through-sale" [saleMeansSource] af
    "Der Verkauf ist der gesetzliche Weg zur Befriedigung aus der Pfandsache."
    (f.security.secures f.activation [saleMeansSource]) t,
   branch "1228-ordinary-sale-authorized-for-mature-monetary-extent" [maturitySource, monetarySource] af
    s!"Der Pfandgläubiger ist wegen der fälligen gesicherten Geldforderung im belegten Umfang von {f.maturity.outstandingDue.units} {f.maturity.outstandingDue.currencyUnit} zum Pfandverkauf berechtigt."
    f.guard t]

private def SaleAuthority.computedFirst (f : SaleAuthority) : Option Tick := do
  let secured ← (MovablePledges.securedSatisfactionRule f.security.pledge f.security.method f.activation).eventAt
  let due ← tick f.maturity.dueSince
  let monetary ← match f.form with
    | .originallyForMoney _ => some secured
    | .convertedToMoney c => tick c.conversion
    | _ => none
  return max secured (max due monetary)

def firstAuthorityRule (f : SaleAuthority) (timelineComplete : Evidence) : Branch String :=
  let refs := [maturitySource, monetarySource]
  let time := f.computedFirst
  branch "1228-first-time-of-ordinary-sale-authority" refs f.security.key.id
    "Die erste Verkaufsberechtigung ist zeitlich bestimmt. Maßgeblich ist das Zusammentreffen von gesicherter Forderung, einschlägiger Fälligkeit und gegebenenfalls Umwandlung in Geld."
    (.all [f.guard,
      premise "Die rechtlich vollständige Ereignisfolge bestimmt hier die erste Verkaufsberechtigung" timelineComplete refs,
      match time with
      | some _ => .top
      | none => gap "Erste Zeitmarke für alle maßgeblichen Bedingungen der Verkaufsberechtigung" refs]) time

inductive ForfeitureEffect where
  | ownershipAccrues | ownershipMustBeConveyed | anotherEffect | unknown | disputed
  deriving Repr

inductive ForfeitureBeneficiary where
  | pledgeCreditorAtAgreement (statusLegallyEstablished : Evidence)
  | contemplatedCreditorForThisPledge (roleLegallyEstablishedForThisClause : Evidence)
  | outside | unknown | disputed
  deriving Repr

inductive ClauseTiming where
  | beforeAuthorityProvedIndependently (noAuthorityHadArisenWhenClauseWasAgreed : Evidence)
  | fromFirstSaleConditions (theseFactsCompletelyDetermineFirstLegalAuthority : Evidence)
      (agreedBeforeAuthorityAtTheSameRecordedMark : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

structure ForfeitureClause where
  pledge : PledgeKey
  id : String
  beneficiary : String
  concluded : Observation
  beneficiaryRole : ForfeitureBeneficiary := .unknown
  triggeredIfCreditorNotSatisfiedOrNotSatisfiedTimely : Evidence := .unknown
  ownershipEffect : ForfeitureEffect
  timing : ClauseTiming
  deriving Repr

private def ForfeitureClause.early (z : ForfeitureClause) (f : SaleAuthority) : Guard :=
  let refs := [forfeitureSource]
  match z.timing with
  | .beforeAuthorityProvedIndependently established =>
    premise "Zum datierten Abschluss dieser Abrede war die konkret betroffene Verkaufsberechtigung noch nicht eingetreten"
      established refs
  | .fromFirstSaleConditions fully sameMark =>
    let first := firstAuthorityRule f fully
    .all [first.guard,
      match first.eventAt, tick z.concluded with
      | some first, some contractAt =>
        if first == contractAt then premise "Abrede und erster Eintritt der Verkaufsberechtigung sind am selben Zeitstempel rechtlich geordnet"
          sameMark refs else .check "Abrede ist vor dem ersten Eintritt der Verkaufsberechtigung getroffen" (contractAt < first)
      | _, _ => gap "Frühester Zeitpunkt der Verkaufsberechtigung und Zeitpunkt der Abrede" refs]
  | .unknown => gap "Zeitliches Verhältnis zwischen Vereinbarung und Eintritt der Verkaufsberechtigung" refs
  | .disputed => premise "Zeitliche Zuordnung der Verfallabrede ist streitig" .disputed refs

def forfeitureRule (f : SaleAuthority) (z : ForfeitureClause) : Branch String :=
  let refs := [forfeitureSource]
  let ownership := match z.ownershipEffect with
    | .ownershipAccrues => premise "Eigentum an dieser Pfandsache soll kraft Abrede zufallen" .yes refs
    | .ownershipMustBeConveyed => premise "Eigentum an dieser Pfandsache soll aufgrund der Abrede übertragen werden" .yes refs
    | .anotherEffect => .bottom
    | .unknown => gap "Die Abrede regelt einen Eigentumszufall oder eine Eigentumsübertragung" refs
    | .disputed => premise "Eigentumsbezogene Wirkung der Abrede ist streitig" .disputed refs
  branch "1229-early-forfeiture-agreement-is-void" refs z.id
    "Die vor der Verkaufsberechtigung getroffene Abrede über den Eigentumserwerb des Pfandgläubigers bei ausbleibender oder verspäteter Befriedigung ist nichtig."
    (.all [f.security.guard refs, .check "Verfallabrede und begünstigte Person sind für genau diese Pfandsache individualisiert"
        (z.pledge == f.security.key && !z.id.isEmpty && !z.beneficiary.isEmpty),
      z.concluded.seen f.asOf "Zeitlich festgestellter Abschluss der konkreten Verfallabrede" refs,
      match z.beneficiaryRole with
      | .pledgeCreditorAtAgreement verified => premise "Begünstigter ist bei der Vereinbarung rechtlich Pfandgläubiger dieses Pfandes" verified refs
      | .contemplatedCreditorForThisPledge verified => premise "Der Begünstigte ist der bei der Abrede für genau diese Verpfändung konkret vorgesehene und von der Verfallregel erfasste Pfandgläubiger" verified refs
      | .outside => .bottom
      | .unknown => gap "Rechtliche Zuordnung der Stellung des Begünstigten bei der Verfallabrede" refs
      | .disputed => premise "Pfandgläubigerstellung des Begünstigten bei der Verfallabrede ist streitig" .disputed refs,
      premise "Versprochener Eigentumserwerb knüpft an ausbleibende oder verspätete Befriedigung an"
        z.triggeredIfCreditorNotSatisfiedOrNotSatisfiedTimely refs,
      ownership, z.early f]) (tick z.concluded)

structure DifferentChoiceRule where
  portfolio : String
  clause : String
  applicableAndEffectiveForThisSelection : Evidence := .unknown
  permitsExactlyTheProposedSelection : Evidence := .unknown
  furtherDifferentRulesExcluded : Evidence := .unknown
  deriving Repr

inductive SelectionRule where
  | ordinary (otherDeterminationExcluded : Evidence)
  | special (caseRule : DifferentChoiceRule)
  | unknown | disputed
  deriving Repr

structure SelectionForSale where
  portfolio : MultiplePledge
  members : List PledgedMember
  selected : List MovablesTitle.ObjectKey
  rule : SelectionRule
  chosenNumberDoesNotExceedWhatSatisfactionRequires : Evidence := .unknown
  deriving Repr

private def SelectionForSale.scope (r : SelectionForSale) (f : SaleAuthority) : Guard :=
  let refs := [choiceSource, necessarySource]
  let properties := PledgeReturnAndClaims.multiplePledgeRules r.portfolio r.members
  let knownProperty (item : MovablesTitle.ObjectKey) : Guard :=
    match (r.members.zip properties).filter (fun member => member.1.security.key.object == item) with
    | [] => gap s!"Zugehörigkeit von {item.thing} zu mehreren gemeinsam haftenden Pfändern ist für diese Auswahl offen" refs
    | proofs => .any (proofs.map (fun (_, proof) => proof.guard))
  .all ([f.guard,
    .check "Mehrere Pfänder und Verkaufsbefugnis betreffen dieselbe Forderung und denselben Gläubiger"
      (r.portfolio.claim == f.claim && r.portfolio.creditor == f.security.holder),
    ordered r.portfolio.comparedAt f.security.atTime same "Auswahl und Verkaufsbefugnis sind für denselben Bezugszeitpunkt geprüft" refs,
    .check "Vorgeschlagene Verkaufsmenge enthält mindestens eine Sache und führt keinen Gegenstand doppelt"
      (!r.selected.isEmpty && r.selected.eraseDups.length == r.selected.length),
    knownProperty f.security.key.object] ++ r.selected.map knownProperty)

private def SelectionForSale.regular (r : SelectionForSale) : Guard :=
  let refs := [choiceSource, differentSelectionSource]
  match r.rule with
  | .ordinary ruledOut => premise "Bei diesen Pfändern ist eine abweichende Auswahlbestimmung rechtlich ausgeschlossen" ruledOut refs
  | .special designated =>
    if designated.portfolio != r.portfolio.id || designated.clause.isEmpty then
      gap "Abweichende Auswahlbestimmung für genau diese Pfänder" refs
    else .all [.deny (premise "Verzeichnete abweichende Auswahlbestimmung gilt rechtlich in diesem konkreten Kontext"
        designated.applicableAndEffectiveForThisSelection refs),
      premise "Weitere abweichende Auswahlbestimmungen sind ausgeschlossen" designated.furtherDifferentRulesExcluded refs]
  | .unknown => gap "Abweichende Bestimmung zur Auswahl dieser Pfänder" refs
  | .disputed => premise "Abweichende Bestimmung zur Auswahl dieser Pfänder ist streitig" .disputed refs

private def SelectionForSale.special (r : SelectionForSale) : Guard × Guard :=
  let refs := [differentSelectionSource]
  match r.rule with
  | .ordinary ruledOut => (.all [.deny (premise "Abweichende Bestimmung ist ausgeschlossen" ruledOut refs),
      gap "Belegte besondere Auswahlbestimmung" refs], .bottom)
  | .special designated =>
    if designated.portfolio != r.portfolio.id || designated.clause.isEmpty then
      let missing := gap "Eine besondere Bestimmung ist für genau diese Pfänder und Auswahl beizubringen" refs
      (missing, missing)
    else (premise "Bezeichnete abweichende Auswahlbestimmung gilt rechtlich im konkreten Kontext"
        designated.applicableAndEffectiveForThisSelection refs,
      premise "Die konkret vorgeschlagene Auswahl entspricht dieser abweichenden Bestimmung" designated.permitsExactlyTheProposedSelection refs)
  | .unknown => let missing := gap "Besondere Bestimmung und ihr Inhalt bleiben offen" refs; (missing, missing)
  | .disputed => let conflict := premise "Besondere Bestimmung und ihre Reichweite sind streitig" .disputed refs; (conflict, conflict)

def selectionRules (f : SaleAuthority) (r : SelectionForSale) : List (Branch String) :=
  let scope := r.scope f
  let (exception, exceptionPermits) := r.special
  let limit := premise "Die Zahl der zum Verkauf vorgeschlagenen Pfänder hält die Grenze der zur Befriedigung erforderlichen Anzahl ein"
    r.chosenNumberDoesNotExceedWhatSatisfactionRequires [necessarySource]
  let subject := r.portfolio.id
  let t := tick f.security.atTime
  [branch "1230-creditor-may-select-under-the-default-power" [choiceSource] subject
    "Der Gläubiger darf die zur Veräußerung vorgesehenen Pfänder unter den einschlägigen Pfandsachen auswählen."
    (.all [scope, r.regular, limit]) t,
   branch "1230-effective-selection-rule-qualifies-the-default-power" [differentSelectionSource] subject
    "Die rechtlich wirksame abweichende Bestimmung regelt die Auswahl der Pfänder."
    (.all [scope, exception]) t,
   branch "1230-proposed-selection-under-the-effective-specific-rule" [differentSelectionSource, necessarySource] subject
    "Die vorgeschlagene Auswahl entspricht der konkret geltenden Bestimmung und hält die gesetzliche Erforderlichkeitsgrenze ein."
    (.all [scope, exception, exceptionPermits, limit]) t,
   branch "1230-proposed-count-of-pledges-is-within-necessary-limit" [necessarySource] subject
    "Der Gläubiger bringt für den Befriedigungszweck im geprüften Vorschlag nur die hierfür erforderliche Zahl von Pfändern zum Verkauf."
    (.all [scope, limit]) t,
   branch "1230-excess-pledges-may-not-be-put-up-for-sale" [necessarySource] subject
    "Die konkret vorgeschlagene Zahl übersteigt die belegte erforderliche Zahl. Diese Auswahl ist in ihrem Umfang unzulässig."
    (.all [scope, .deny limit]) t]

inductive RankingBasis where
  | chronological (specialPriorityChangeExcluded : Evidence)
  | otherwiseAssessed (juniorInThisRankRelationship : Evidence)
  | unknown | disputed
  deriving Repr

structure SubordinateSale where
  senior : PledgeAt
  junior : SaleAuthority
  sale : String
  rank : RankingBasis
  proposedDeliveryIsForTheJuniorSale : Evidence := .unknown
  seniorInPossessionAtTheRelevantTime : Evidence := .unknown
  seniorPersonallyConductsTheSale : Evidence := .unknown
  deriving Repr

private def SubordinateSale.rankGuard (r : SubordinateSale) (refs : List String) : Guard :=
  match r.rank with
  | .chronological noSpecial =>
    let compared : MovablePledges.PledgeRankComparison :=
      ⟨r.senior.pledge, r.senior.method, r.junior.security.pledge, r.junior.security.method, noSpecial⟩
    match (MovablePledges.comparativeRankRules compared).find? (·.id == "1209-first-created-pledge-ranks-first-without-special-priority") with
    | some result => result.guard
    | none => gap "Zeitlich begründeter Rangvorrang des bezeichneten älteren Pfandrechts" refs
  | .otherwiseAssessed relation => premise "Nach der rechtlich tragfähigen Rangbeurteilung steht gerade dieses Pfandrecht dem zuerst bezeichneten Pfandrecht im Rang nach"
      relation refs
  | .unknown => gap "Begründeter Rang zwischen den konkreten Pfandrechten an dieser Pfandsache" refs
  | .disputed => premise "Maßgeblicher Rang der konkreten Pfandrechte ist streitig" .disputed refs

private def SubordinateSale.guard (r : SubordinateSale) (refs : List String) : Guard :=
  .all [r.senior.guard refs, r.junior.guard,
    .check "Rangbeziehung ist zwischen zwei verschiedenen Pfandgläubigern und Pfandrechten an derselben Sache individualisiert"
      (!r.sale.isEmpty && r.senior.key.object == r.junior.security.key.object && r.senior.key != r.junior.security.key &&
        r.senior.holder != r.junior.security.holder),
    ordered r.senior.atTime r.junior.security.atTime same "Rang, Besitz und Verkaufsbefugnis beziehen sich auf dieselbe maßgebliche Zeit" refs,
    r.rankGuard refs]

def subordinateSaleRules (r : SubordinateSale) : List (Branch String) :=
  let t := tick r.junior.security.atTime
  let delivery := [noDeliveryToJuniorSource]
  let objection := [noObjectionSource]
  [branch "1232-senior-owes-no-surrender-to-junior-for-that-sale" delivery r.sale
    "Der vorrangige Pfandgläubiger schuldet dem nachrangigen Pfandgläubiger nach § 1232 keine Herausgabe der Sache zu dessen Verkauf."
    (.all [r.guard delivery, premise "Der konkrete Herausgabezweck ist der Verkauf durch den nachrangigen Pfandgläubiger"
      r.proposedDeliveryIsForTheJuniorSale delivery]) t,
   branch "1232-senior-without-possession-or-own-sale-cannot-object" objection r.sale
    "Der vorrangige Pfandgläubiger kann dem Verkauf des nachrangigen Pfandgläubigers unter den geprüften Besitz- und Verkaufsumständen nicht widersprechen."
    (.all [r.guard objection,
      .deny (premise "Der vorrangige Pfandgläubiger besitzt die Pfandsache zur maßgeblichen Zeit" r.seniorInPossessionAtTheRelevantTime objection),
      .deny (premise "Der vorrangige Pfandgläubiger betreibt im maßgeblichen Zeitpunkt selbst den Verkauf dieser Sache"
        r.seniorPersonallyConductsTheSale objection)]) t]

inductive SurrenderRank where
  | noApplicableSuperiorRight (obstructionIsLegallyExcluded : Evidence)
  | evaluatedPair (relation : SubordinateSale)
      (jointCustodianRouteDespiteSuperiorRightLegallyCleared : Evidence := .unknown)
  | unknown | disputed
  deriving Repr

inductive AppropriatelyScopedPossession where
  | sole | joint | noPossession | unknown | disputed
  deriving Repr

structure CustodianDemand where
  pledge : PledgeKey
  matter : String
  byPledgor : String
  addressedToCreditor : String
  received : Observation
  effectiveDemandForCommonCustody : Evidence := .unknown
  deriving Repr

inductive CustodySelection where
  | noSuchDemand (demandHasBeenRuledOut : Evidence)
  | demand (event : CustodianDemand)
  | unknown | disputed
  deriving Repr

structure SaleSurrender where
  pledge : PledgeKey
  id : String
  pledgor : String
  presentRightsHolder : String
  snapshot : Observation
  creditorPossession : AppropriatelyScopedPossession
  appropriateRespondentForThisSurrender : Evidence := .unknown
  pledgorForThisAct : Evidence := .unknown
  demand : CustodySelection := .unknown
  deriving Repr

structure JointCustodianAcceptance where
  pledge : PledgeKey
  matter : String
  recipient : String
  deliveredToCustodian : Observation
  bindsToMakeAvailable : Observation
  jointlyDesignatedForThisSurrender : Evidence := .unknown
  actualDeliveryToThisCustodian : Evidence := .unknown
  legallyCommitsToMakeThisThingAvailableForSale : Evidence := .unknown
  deriving Repr

private def SaleSurrender.guard (s : SaleSurrender) (f : SaleAuthority) : Guard :=
  let refs := [producePledgeSource]
  .all [f.guard,
    .check "Herausgabebegehren betrifft genau die Pfandsache und eine bestimmte andere zur Herausgabe in Anspruch genommene Person"
      (s.pledge == f.security.key && !s.id.isEmpty && !s.presentRightsHolder.isEmpty && s.presentRightsHolder != f.security.holder),
    ordered s.snapshot f.security.atTime same "Herausgabebegehren und sachliche Verkaufsberechtigung sind zeitlich zugeordnet" refs,
    premise "Diese Person ist im konkreten Herausgabeverhältnis der richtige Adressat" s.appropriateRespondentForThisSurrender refs,
    match s.creditorPossession with
    | .joint | .noPossession => .top
    | .sole => .bottom
    | .unknown => gap "Ist der Pfandgläubiger in dieser Angelegenheit bereits Alleinbesitzer?" refs
    | .disputed => premise "Besitzlage des Pfandgläubigers ist streitig" .disputed refs]

private def SaleSurrender.custodyRequested (s : SaleSurrender) (f : SaleAuthority) : Guard :=
  let refs := [commonCustodianSource]
  match s.demand with
  | .noSuchDemand noneChecked => .all [.deny (premise "Es ist ausdrücklich geprüft, dass kein einschlägiges Verwahrungsverlangen vorliegt"
      noneChecked refs), gap "Konkret wirksames Verwahrungsverlangen" refs]
  | .demand d =>
    if d.pledge != s.pledge || d.matter != s.id || d.byPledgor != s.pledgor || d.addressedToCreditor != f.security.holder then
      gap "Verwahrungsverlangen desselben Verpfänders in dieser Angelegenheit" refs
    else .all [.check "Ein zugeordnetes Verlangen bezeichnet den Verpfänder" !s.pledgor.isEmpty,
      premise "Genau diese Person war bei dem rechtlich beachtlichen Verlangen der Verpfänder"
        s.pledgorForThisAct refs,
      ordered d.received s.snapshot Moment.noLaterThan "Verwahrungsverlangen ist beim Herausgabebefund wirksam mitgeteilt" refs,
      premise "Ein rechtlich wirksames Verlangen nach Ablieferung an einen gemeinschaftlichen Verwahrer ist auf diese Sache bezogen"
        d.effectiveDemandForCommonCustody refs]
  | .unknown => gap "Rechtlich einschlägiges Verlangen des Verpfänders nach gemeinschaftlicher Verwahrung" refs
  | .disputed => premise "Das auf diese Sache bezogene Verwahrungsverlangen ist streitig" .disputed refs

private def JointCustodianAcceptance.guard (a : JointCustodianAcceptance) (s : SaleSurrender) (f : SaleAuthority) : Guard :=
  let refs := [commonCustodianSource, custodianCommitmentSource]
  .all [.check "Aufnahme durch den gemeinschaftlichen Verwahrer betrifft dieselbe Sache und dasselbe Verwahrungsverlangen"
      (a.pledge == s.pledge && a.matter == s.id && !a.recipient.isEmpty),
    (match s.demand with
    | .demand d => ordered d.received a.deliveredToCustodian Moment.noLaterThan "Ablieferung erfolgt nach dem zugeordneten Verwahrungsverlangen" refs
    | _ => gap "Zuordnung der vollzogenen Ablieferung zum Verlangen" refs),
    ordered s.snapshot a.deliveredToCustodian Moment.noLaterThan "Ablieferung erfüllt das zum Bezugszeitpunkt festgestellte Herausgabeverhältnis" refs,
    a.deliveredToCustodian.seen f.asOf "Tatsächliche Ablieferung der Pfandsache an den konkret bezeichneten Verwahrer" refs,
    premise "Der konkret benannte Empfänger ist gemeinschaftlich zur Verwahrung für diese Veräußerung bestimmt"
      a.jointlyDesignatedForThisSurrender refs,
    premise "Gerade diese Pfandsache ist tatsächlich dem bezeichneten Verwahrer abgeliefert worden"
      a.actualDeliveryToThisCustodian refs,
    ordered a.bindsToMakeAvailable a.deliveredToCustodian same "Rechtlich wirksame Bereitstellungsverpflichtung wurde bei der Ablieferung übernommen" refs,
    premise "Der Verwahrer verpflichtet sich rechtlich, genau dieses Pfand zum Verkauf bereitzustellen"
      a.legallyCommitsToMakeThisThingAvailableForSale refs]

private def SaleSurrender.rankClarity (s : SaleSurrender) (f : SaleAuthority) (rank : SurrenderRank) : Guard × Guard :=
  let refs := [producePledgeSource, noDeliveryToJuniorSource]
  let openResult := gap "Ob dem Herausgabeverlangen ein Vorrang dieses Anspruchsgegners nach § 1232 entgegensteht" refs
  match rank with
  | .noApplicableSuperiorRight checked =>
    let cleared := premise "Ein Zurückhalten kraft eines rechtlichen Rangvorrangs gegenüber genau diesem Herausgabeverlangen ist ausgeschlossen"
      checked refs
    (cleared, cleared)
  | .evaluatedPair r jointRoute =>
    let samePartiesAndThing := r.senior.key.object == s.pledge.object && r.senior.holder == s.presentRightsHolder &&
      r.junior.security.key == f.security.key && r.junior.claim == f.claim && r.junior.security.holder == f.security.holder && r.sale == s.id
    let dates := ordered r.junior.security.atTime s.snapshot same "Rangentscheidung betrifft diese Sache, Beteiligten und denselben Bezugszeitpunkt" refs
    match (subordinateSaleRules r).find? (·.id == "1232-senior-owes-no-surrender-to-junior-for-that-sale") with
    | some result =>
      if samePartiesAndThing && dates.established && result.supported then
        let direct := Guard.deny (.all [dates, result.guard])
        let joint := premise "Eine eigenständige Pflicht zur Ablieferung gerade an einen gemeinschaftlichen Verwahrer trotz des festgestellten Vorrangs ist rechtlich geprüft"
          jointRoute [commonCustodianSource, noDeliveryToJuniorSource]
        (direct, joint)
      else (openResult, openResult)
    | none => (openResult, openResult)
  | .unknown => (openResult, openResult)
  | .disputed =>
    let conflict := premise "Rangwirkung gegenüber dem konkret bezeichneten Herausgabeverlangen ist streitig" .disputed refs
    (conflict, conflict)

def surrenderRules (f : SaleAuthority) (s : SaleSurrender) (acceptance : Option JointCustodianAcceptance := none)
    (rank : SurrenderRank := .unknown) : List (Branch String) :=
  let core := s.guard f
  let choice := s.custodyRequested f
  let (directClear, jointClear) := s.rankClarity f rank
  let direct := Guard.all [core, .deny choice, directClear]
  let joint := Guard.all [core, choice, jointClear]
  let claim := Guard.all [core, .any [.all [directClear, jointClear], direct, joint]]
  let date := tick s.snapshot
  let actual := match acceptance with
    | some a => a.guard s f
    | none => gap "Tatsächliche Ablieferung und dabei übernommene Bereitstellungsverpflichtung des gemeinschaftlichen Verwahrers"
        [commonCustodianSource, custodianCommitmentSource]
  [branch "1231-surrender-may-be-required-for-sale" [producePledgeSource] s.id
    "Der verkaufsberechtigte Pfandgläubiger kann zum Verkauf Herausgabe aus der festgestellten Besitzlage verlangen. Der Empfänger richtet sich nach einem etwaigen Verwahrungsverlangen."
    claim date,
   branch "1231-surrender-directly-to-creditor-without-custodian-demand" [producePledgeSource, commonCustodianSource] s.id
    "Die Herausgabe zum Verkauf ist in dieser Angelegenheit unmittelbar an den Pfandgläubiger zu leisten."
    direct date,
   branch "1231-deliver-to-joint-custodian-on-pledgors-demand" [commonCustodianSource] s.id
    "Auf Verlangen des Verpfänders erfolgt statt unmittelbarer Übergabe die Ablieferung an den gemeinschaftlichen Verwahrer."
    joint date,
   branch "1231-custodian-must-bind-to-make-pledge-available-at-delivery" [custodianCommitmentSource] s.id
    "Bei Ablieferung muss sich der gemeinschaftliche Verwahrer verpflichten, das Pfand zum Verkauf bereitzustellen."
    joint date,
   branch "1231-joint-delivery-with-undertaking-is-established" [commonCustodianSource, custodianCommitmentSource] s.id
    "Die rechtlich zugeordnete Ablieferung an den gemeinschaftlichen Verwahrer und dessen Bereitstellungsverpflichtung sind tatsächlich belegt."
    (.all [joint, actual]) (acceptance.bind (fun a => tick a.deliveredToCustodian))]

private def date (day : Std.Time.Day.Ordinal) : Moment := ⟨Std.Time.PlainDate.ofYearMonthDayClip 2030 7 day, 0⟩
private def onDay (day : Std.Time.Day.Ordinal) : Observation := .occurred (date day)
private def owner := "Adem"
private def creditor := "Edda"
private def predecessor := "Ira"
private def debtor := "Rami"
private def claim := "Gesicherte Forderung R13"
private def thing : MovablesTitle.Object := ⟨⟨"Bewegliches Pfand T13", .movable⟩, none⟩
private def furtherThing : MovablesTitle.Object := ⟨⟨"Weiteres Pfand T14", .movable⟩, none⟩
private def differentKey : PledgeKey := ⟨"Anderes Pfand Z1", ⟨"Fremde Sache Z", none⟩⟩
private def evaluatedAt := date 26
private def reviewed := onDay 14

private def create (id : String) (item : MovablesTitle.Object) (holder : String)
    (agreementDate completionDate : Std.Time.Day.Ordinal) : MovablePledges.PledgeCase := {
  context := ⟨id, item, owner, holder, evaluatedAt, .yes, [⟨item.key, date completionDate, .before, .ownership owner, .yes⟩]⟩
  claim := ⟨claim, debtor, holder, .yes, .present .yes⟩
  agreement := ⟨⟨item.key, owner, holder, onDay agreementDate, .yes⟩, claim, .yes, .yes⟩
  route := .jointPossession ⟨⟨item.key, owner, holder, onDay completionDate, .yes⟩, .underJointLock .yes, .yes, .yes⟩ }

private def security := PledgeAt.mk (create "Pfand T13" thing creditor 5 6) .byOwner reviewed creditor .yes
private def earlier := PledgeAt.mk (create "Früheres Pfand T13" thing predecessor 2 3) .byOwner reviewed predecessor .yes
private def otherSecurity := PledgeAt.mk (create "Pfand T14" furtherThing creditor 5 6) .byOwner reviewed creditor .yes
private def activationOf (s : PledgeAt) : SecuredClaimActivation := {
  pledge := s.key.id, claim := s.pledge.claim.id, exactClaimStillSecuredInThisReview := .yes }
private def securityMaturity : MatureClaim := ⟨claim, claim, .part, ⟨4200, "Cent"⟩, onDay 10, .yes⟩
private def authorised : SaleAuthority := ⟨security, activationOf security, .originallyForMoney .yes, securityMaturity⟩
private def unmatured : SaleAuthority := { authorised with maturity := { securityMaturity with extent := .notDue } }
private def conversion : ConversionToMoney := ⟨security.key, claim, "Geldsurrogat G13", onDay 12, .yes, .yes, .yes⟩
private def converted : SaleAuthority := { authorised with
  form := .convertedToMoney conversion
  maturity := { securityMaturity with particularMoneyClaim := conversion.monetaryClaim } }
private def laterConversion : SaleAuthority := { converted with form := .convertedToMoney { conversion with conversion := onDay 15 } }
private def unknownCarryOver : ConversionToMoney := { conversion with preconversionMaturityLegallyCarriesOver := .unknown }
private def moneyConversionUnknown : SaleAuthority := { converted with form := .convertedToMoney unknownCarryOver }

private def foreclosureClause : ForfeitureClause := ⟨security.key, "Verfallabrede V13", creditor, onDay 9,
  .pledgeCreditorAtAgreement .yes, .yes, .ownershipAccrues, .fromFirstSaleConditions .yes .unknown⟩
private def advanceClause : ForfeitureClause := { foreclosureClause with
  concluded := onDay 4, beneficiaryRole := .contemplatedCreditorForThisPledge .yes,
  timing := .beforeAuthorityProvedIndependently .yes, ownershipEffect := .ownershipMustBeConveyed }

private def portfolio : MultiplePledge := ⟨"Pfandmehrheit P13", claim, creditor, reviewed, .yes, .yes⟩
private def available : List PledgedMember := [⟨portfolio.id, security, activationOf security, .yes⟩,
  ⟨portfolio.id, otherSecurity, activationOf otherSecurity, .yes⟩]
private def chosen : SelectionForSale := ⟨portfolio, available, [security.key.object], .ordinary .yes, .yes⟩
private def differentChoice : DifferentChoiceRule := ⟨portfolio.id, "Sonderregel SB13", .yes, .yes, .yes⟩
private def excessive : SelectionForSale := { chosen with
  selected := [security.key.object, otherSecurity.key.object], chosenNumberDoesNotExceedWhatSatisfactionRequires := .no }
private def selectedByTerms : SelectionForSale := { chosen with rule := .special differentChoice }
private def specialWayExceedsLimit : SelectionForSale := { excessive with rule := .special differentChoice }
private def unselectedConflict : SelectionForSale := { chosen with
  members := available ++ [⟨portfolio.id, otherSecurity, activationOf otherSecurity, .no⟩] }

private def surrender : SaleSurrender := ⟨security.key, "Herausgabe zur Verwertung HV13", owner, "Mitbesitzer Lior", reviewed,
  .joint, .yes, .yes, .noSuchDemand .yes⟩
private def custodianDemand : CustodianDemand := ⟨security.key, surrender.id, owner, creditor, onDay 13, .yes⟩
private def surrenderToCustodian : SaleSurrender := { surrender with demand := .demand custodianDemand }
private def correctDeposit : JointCustodianAcceptance := ⟨security.key, surrender.id, "Gemeinsamer Verwahrer Jo", onDay 16,
  onDay 16, .yes, .yes, .yes⟩
private def demandOnAnotherPledge : SaleSurrender := { surrender with demand := .demand { custodianDemand with pledge := differentKey } }
private def subordinate : SubordinateSale := ⟨earlier, authorised, "Nachrangiger Verkauf NV13", .chronological .yes, .yes, .no, .no⟩
private def seniorInPossession : SubordinateSale := { subordinate with seniorInPossessionAtTheRelevantTime := .yes }
private def seniorConductsSale : SubordinateSale := { subordinate with seniorPersonallyConductsTheSale := .yes }
private def requestAgainstSenior : SaleSurrender := { surrender with presentRightsHolder := earlier.holder }
private def matchingSuperiorRank : SubordinateSale := { seniorInPossession with sale := requestAgainstSenior.id }
private def seniorJointSurrender : SaleSurrender := { surrenderToCustodian with presentRightsHolder := earlier.holder }
private def clearedSurrender (f : SaleAuthority) (s : SaleSurrender) (proof : Option JointCustodianAcceptance := none) : List (Branch String) :=
  surrenderRules f s proof (.noApplicableSuperiorRight .yes)

private def findBranch (xs : List (Branch String)) (id : String) : Option (Branch String) := xs.find? (·.id == id)
private def supports (xs : List (Branch String)) (id : String) : Bool := ((findBranch xs id).map (·.supported)).getD false
private def refutes (xs : List (Branch String)) (id : String) : Bool := ((findBranch xs id).map (·.guard.established false)).getD false
private def openBy (xs : List (Branch String)) (id : String) : Bool :=
  ((findBranch xs id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def disputedBy (xs : List (Branch String)) (id : String) : Bool :=
  ((findBranch xs id).map (fun b => (b.guard.gaps).any (·.evidence == .disputed))).getD false

private def authorityBranch := "1228-ordinary-sale-authorized-for-mature-monetary-extent"
private def choiceBranch := "1230-creditor-may-select-under-the-default-power"
private def alternativeChoiceBranch := "1230-proposed-selection-under-the-effective-specific-rule"
private def excessBranch := "1230-excess-pledges-may-not-be-put-up-for-sale"
private def surrenderBranch := "1231-surrender-may-be-required-for-sale"
private def directBranch := "1231-surrender-directly-to-creditor-without-custodian-demand"
private def custodianBranch := "1231-deliver-to-joint-custodian-on-pledgors-demand"
private def performedBranch := "1231-joint-delivery-with-undertaking-is-established"
private def noDeliveryBranch := "1232-senior-owes-no-surrender-to-junior-for-that-sale"
private def noObjectionBranch := "1232-senior-without-possession-or-own-sale-cannot-object"

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem salePowerRequiresMatureMoneyAndComputesItsFirstKnownTime :
    supports (saleAuthorityRules authorised) authorityBranch = true ∧
    supports (saleAuthorityRules { authorised with maturity := { securityMaturity with extent := .full } }) authorityBranch = true ∧
    refutes (saleAuthorityRules unmatured) authorityBranch = true ∧
    refutes (saleAuthorityRules { authorised with form := .remainsNonMonetary .yes }) authorityBranch = true ∧
    supports (saleAuthorityRules converted) authorityBranch = true ∧
    refutes (saleAuthorityRules laterConversion) authorityBranch = true ∧
    openBy (saleAuthorityRules moneyConversionUnknown) authorityBranch = true ∧
    ((firstAuthorityRule authorised .yes).eventAt == tick (onDay 10)) = true ∧
    ((firstAuthorityRule converted .yes).eventAt == tick (onDay 12)) = true := by decide

set_option maxRecDepth 8192 in
theorem forfeitureDependsOnOwnershipEffectAndTheFirstSaleAuthority :
    (forfeitureRule authorised foreclosureClause).supported = true ∧
    (forfeitureRule unmatured advanceClause).supported = true ∧
    (forfeitureRule authorised { foreclosureClause with concluded := onDay 11 }).guard.established false = true ∧
    (forfeitureRule authorised { foreclosureClause with concluded := onDay 10 }).supported = false ∧
    (forfeitureRule authorised { foreclosureClause with concluded := onDay 10 }).guard.established false = false ∧
    (forfeitureRule authorised { foreclosureClause with ownershipEffect := .anotherEffect }).guard.established false = true ∧
    (forfeitureRule converted { foreclosureClause with concluded := onDay 11 }).supported = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem selectionMayFollowSpecialTermsButAlwaysRespectsTheNecessaryNumber :
    supports (selectionRules authorised chosen) choiceBranch = true ∧
    supports (selectionRules authorised excessive) excessBranch = true ∧
    refutes (selectionRules authorised excessive) choiceBranch = true ∧
    supports (selectionRules authorised selectedByTerms) alternativeChoiceBranch = true ∧
    refutes (selectionRules authorised selectedByTerms) choiceBranch = true ∧
    refutes (selectionRules authorised specialWayExceedsLimit) alternativeChoiceBranch = true ∧
    openBy (selectionRules authorised { chosen with rule := .unknown }) choiceBranch = true ∧
    openBy (selectionRules authorised unselectedConflict) choiceBranch = true ∧
    disputedBy (selectionRules authorised unselectedConflict) choiceBranch = true ∧
    disputedBy (selectionRules authorised { chosen with members := available ++ [⟨portfolio.id, security, activationOf security, .no⟩] }) choiceBranch = true := by decide

set_option maxRecDepth 8192 in
theorem jointCustodyDisplacesDirectSurrenderAndNeedsAContemporaneousUndertaking :
    supports (clearedSurrender authorised surrender) directBranch = true ∧
    refutes (clearedSurrender authorised { surrender with creditorPossession := .sole }) surrenderBranch = true ∧
    refutes (clearedSurrender unmatured surrender) surrenderBranch = true ∧
    supports (clearedSurrender authorised surrenderToCustodian) custodianBranch = true ∧
    refutes (clearedSurrender authorised surrenderToCustodian) directBranch = true ∧
    openBy (clearedSurrender authorised demandOnAnotherPledge) directBranch = true ∧
    supports (clearedSurrender authorised surrenderToCustodian (some correctDeposit)) performedBranch = true ∧
    refutes (clearedSurrender authorised surrenderToCustodian (some { correctDeposit with bindsToMakeAvailable := onDay 17 })) performedBranch = true ∧
    openBy (surrenderRules authorised requestAgainstSenior) directBranch = true ∧
    refutes (surrenderRules authorised requestAgainstSenior none (.evaluatedPair matchingSuperiorRank)) directBranch = true ∧
    openBy (surrenderRules authorised seniorJointSurrender none (.evaluatedPair matchingSuperiorRank)) custodianBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem seniorSurrenderDutyAndObjectionDependOnDifferentConditions :
    supports (subordinateSaleRules subordinate) noDeliveryBranch = true ∧
    supports (subordinateSaleRules subordinate) noObjectionBranch = true ∧
    supports (subordinateSaleRules seniorInPossession) noDeliveryBranch = true ∧
    refutes (subordinateSaleRules seniorInPossession) noObjectionBranch = true ∧
    refutes (subordinateSaleRules seniorConductsSale) noObjectionBranch = true ∧
    openBy (subordinateSaleRules { subordinate with seniorPersonallyConductsTheSale := .unknown }) noObjectionBranch = true ∧
    openBy (subordinateSaleRules { subordinate with rank := .unknown }) noDeliveryBranch = true ∧
    refutes (subordinateSaleRules { subordinate with senior := otherSecurity }) noObjectionBranch = true := by decide

private def scenario (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"OS-" ++ id, description, findings, evaluatedAt.tick?, [], issues⟩

private def authorityCases : List PackageCase := [
  scenario "1228-SALE-ON-PARTLY-MATURE-CLAIM" "Genau 42 Euro der weiterhin besicherten Geldforderung sind beim Bezugstag fällig. Ein früherer Eintritt der einschlägigen Fälligkeit ist nach den Fallbelegen ausgeschlossen."
    (saleAuthorityRules authorised ++ [firstAuthorityRule authorised .yes]),
  scenario "1228-SALE-ON-FULLY-MATURE-CLAIM" "Die gesicherte Geldforderung ist innerhalb des geprüften Betrags vollständig fällig."
    (saleAuthorityRules { authorised with maturity := { securityMaturity with extent := .full } }),
  scenario "1228-CANNOT-SELL-BEFORE-MATURITY" "Die gesicherte Geldforderung besteht. Ihre Fälligkeit ist zur maßgeblichen Zeit ausdrücklich noch nicht eingetreten."
    (saleAuthorityRules unmatured),
  scenario "1228-CONVERSION-OF-MATURE-NONMONEY-CLAIM" "Die zunächst nicht in Geld geschuldete Forderung ist in die gesicherte Geldforderung übergegangen. Die frühere Fälligkeit gilt hierfür nach dem konkret rechtlich belegten Umfang weiter."
    (saleAuthorityRules converted ++ [firstAuthorityRule converted .yes]),
  scenario "1228-CLAIM-REMAINS-NONMONETARY" "Eine Umwandlung der weiterhin auf einen anderen Gegenstand gerichteten Forderung ist ausdrücklich nicht eingetreten."
    (saleAuthorityRules { authorised with form := .remainsNonMonetary .yes }),
  scenario "1228-CONVERSION-OCCURS-ONLY-LATER" "Der belegte Übergang in die gesicherte Geldforderung liegt nach dem maßgeblichen Verkaufszeitpunkt."
    (saleAuthorityRules laterConversion),
  scenario "1228-EARLIER-MATURITY-OF-SUBSTITUTE-CLAIM-OPEN" "Die Umwandlung ist belegt. Ob der Fälligkeitseintritt der ursprünglichen Forderung für die Geldforderung fortgilt, bleibt offen."
    (saleAuthorityRules moneyConversionUnknown),
  scenario "1229-FORFEITURE-AGREEMENT-BEFORE-SALE-POWER" "Vereinbart ist Eigentumszufall bei fehlender rechtzeitiger Befriedigung. Die Abrede liegt vor dem rechtlich bekannten Eintritt der Verkaufsberechtigung."
    [forfeitureRule authorised foreclosureClause],
  scenario "1229-PRE-PLEDGE-AGREEMENT-MUST-CONVEY-TITLE" "Die für diese konkrete Verpfändung vorgesehene Pfandgläubigerin soll bei Nichtbefriedigung Eigentum durch Übertragung erhalten. Abrede und Sicherungsbezug sind bereits vor jeder Verkaufsberechtigung festgestellt."
    [forfeitureRule unmatured advanceClause],
  scenario "1229-CLAUSE-LATER-THAN-SALE-POWER" "Die Eigentumsvereinbarung liegt nach der ersten nachgewiesenen Verkaufsberechtigung."
    [forfeitureRule authorised { foreclosureClause with concluded := onDay 11 }]
    ["Andere Wirksamkeitsvoraussetzungen der Vereinbarung sind eigene Rechtsfragen."],
  scenario "1229-SHARED-DATE-WITH-UNORDERED-LEGAL-EVENTS" "Eintritt der Verkaufsberechtigung und Abschluss der Abrede haben denselben Zeitstempel. Ihre rechtliche Reihenfolge ist ungeklärt."
    [forfeitureRule authorised { foreclosureClause with concluded := onDay 10 }],
  scenario "1229-AGREEMENT-WITHOUT-OWNERSHIP-CONSEQUENCE" "Diese inhaltlich gesonderte Vereinbarung regelt keinen Eigentumszufall und keine Eigentumsübertragung."
    [forfeitureRule authorised { foreclosureClause with ownershipEffect := .anotherEffect }]]

private def collateralCases : List PackageCase := [
  scenario "1230-DEFAULT-CHOICE-WITHIN-THE-NECESSARY-COUNT" "Aus mehreren genau zugeordneten Pfändern wählt der Gläubiger eine einzelne Sache. Die Grenze der zur Befriedigung erforderlichen Anzahl hält der Vorschlag ein."
    (selectionRules authorised chosen),
  scenario "1230-PROPOSED-COUNT-EXCEEDS-THE-NECESSARY-NUMBER" "Eine ausgewählte Sache würde zur Befriedigung genügen. Der nach den Fallbelegen vorliegende Vorschlag umfasst zwei Pfänder."
    (selectionRules authorised excessive),
  scenario "1230-VALID-SPECIAL-SELECTION-RULE" "Eine rechtlich wirksame, auf dieselben Pfänder bezogene Sonderbestimmung regelt die Auswahl. Der Vorschlag erfüllt sie und hält die Erforderlichkeitsgrenze ein."
    (selectionRules authorised selectedByTerms),
  scenario "1230-SPECIAL-TERMS-DO-NOT-DISPLACE-QUANTITY-LIMIT" "Die Auswahl folgt der konkreten Sonderbestimmung. Für den Befriedigungszweck ist die Zahl der ausgewählten Pfänder dennoch zu hoch."
    (selectionRules authorised specialWayExceedsLimit),
  scenario "1230-SPECIAL-SELECTION-RULE-OPEN" "Die Anzahl und der Bezug der Pfänder sind rechtlich geprüft. Ob eine abweichende Auswahlbestimmung gilt, ist ungeklärt."
    (selectionRules authorised { chosen with rule := .unknown }),
  scenario "1230-SAME-OBJECT-CONFLICTING-ROSTER" "Zur selben Sache liegen mehrere voneinander abweichende Befunde über die Zugehörigkeit zum Pfandbestand vor."
    (selectionRules authorised { chosen with members := available ++ [⟨portfolio.id, security, activationOf security, .no⟩] }),
  scenario "1230-CONFLICT-ABOUT-ONLY-UNSELECTED-SECOND-OBJECT" "Gewählt ist nur die erste Sache. Die Zugehörigkeit der einzigen weiteren Sache zur Pfandmehrheit ist mit gleicher Identität positiv und negativ belegt."
    (selectionRules authorised unselectedConflict),
  scenario "1231-CO-POSSESSION-RETURN-TO-CREDITOR" "Die verkaufsberechtigte Gläubigerin hat nur Mitbesitz. Ein wirksames Verlangen auf Ablieferung an einen gemeinsamen Verwahrer ist ausdrücklich ausgeschlossen."
    (clearedSurrender authorised surrender),
  scenario "1231-ALREADY-IN-SOLE-POSSESSION" "Die Pfandgläubigerin ist beim relevanten Zeitpunkt im Alleinbesitz."
    (clearedSurrender authorised { surrender with creditorPossession := .sole }),
  scenario "1231-DELIVERY-FOR-SALE-NOT-YET-DUE" "Die Pfandgläubigerin fordert die Herausgabe zum Verkauf schon vor ihrer Verkaufsberechtigung."
    (clearedSurrender unmatured surrender),
  scenario "1231-REQUEST-FOR-DELIVERY-TO-JOINT-CUSTODIAN" "Bei bestehender Verkaufsberechtigung wird anstelle direkter Übergabe wirksam gemeinschaftliche Verwahrung verlangt. Tatsächliche Ablieferung und Zusage sind gesondert festgestellt."
    (clearedSurrender authorised surrenderToCustodian (some correctDeposit)),
  scenario "1231-UNDERTAKING-ONLY-AFTER-DELIVERY" "Die Bereitstellungsverpflichtung wird erst am Folgetag nach Ablieferung rechtlich übernommen."
    (clearedSurrender authorised surrenderToCustodian (some { correctDeposit with bindsToMakeAvailable := onDay 17 })),
  scenario "1231-DEMAND-REFERS-TO-DIFFERENT-PLEDGE" "Das Verwahrungsverlangen bezieht sich auf eine andere, konkret bezeichnete Pfandsache."
    (clearedSurrender authorised demandOnAnotherPledge),
  scenario "1231-1232-SENIOR-DOES-NOT-OWE-DIRECT-RELEASE" "Der namentlich bezeichnete frühere Pfandgläubiger besitzt die Sache. Sein Rangvorrang gegenüber der unmittelbar zur Verwertung herausverlangenden Nachrangigen ist für genau diese Sache und Zeit festgestellt."
    (surrenderRules authorised requestAgainstSenior none (.evaluatedPair matchingSuperiorRank) ++ subordinateSaleRules matchingSuperiorRank),
  scenario "1231-1232-POTENTIAL-SENIOR-OBSTACLE-OPEN" "Der Besitzanspruch aus § 1231 wird geltend gemacht, sein Verhältnis zu einem möglichen Rangvorrang des Besitzers ist offen."
    (surrenderRules authorised requestAgainstSenior),
  scenario "1231-1232-JOINT-CUSTODY-IN-THE-RANK-CASE-OPEN" "Der Vorrang des konkret in Anspruch genommenen Besitzers und das Verwahrungsverlangen sind belegt. Ob unter diesen Umständen ein eigenständiger Ablieferungsanspruch an einen gemeinsamen Verwahrer besteht, ist rechtlich offen."
    (surrenderRules authorised seniorJointSurrender none (.evaluatedPair matchingSuperiorRank) ++ subordinateSaleRules matchingSuperiorRank),
  scenario "1232-SENIOR-NOT-POSSESSING-NOT-SELLING" "Die jeweils rechtlich bestehenden Pfandrechte wurden zu belegten unterschiedlichen Zeitpunkten bestellt. Der Vorrangige besitzt die Sache aktuell nicht und betreibt keinen eigenen Verkauf."
    (subordinateSaleRules subordinate),
  scenario "1232-SENIOR-CURRENTLY-POSSESSES" "Der vorrangige Pfandgläubiger besitzt die Sache im Bezugszeitpunkt."
    (subordinateSaleRules seniorInPossession),
  scenario "1232-SENIOR-CURRENTLY-CONDUCTS-OWN-SALE" "Der vorrangige Pfandgläubiger besitzt die Sache nicht, betreibt aber selbst den Verkauf."
    (subordinateSaleRules seniorConductsSale),
  scenario "1232-OWN-SALE-OPEN" "Fehlender Besitz des Vorrangigen ist festgestellt. Ob er den Verkauf selbst betreibt, bleibt offen."
    (subordinateSaleRules { subordinate with seniorPersonallyConductsTheSale := .unknown }),
  scenario "1232-RANK-NOT-YET-DETERMINED" "Beide Pfandrechte an derselben Sache sind belegt. Der einschlägige Rang ist rechtlich noch nicht bestimmt."
    (subordinateSaleRules { subordinate with rank := .unknown })]

def package : Package :=
  ⟨"ordinary-pledge-sale-authority", "Verkaufsberechtigung, Pfandauswahl und Rang beim Pfandverkauf nach §§ 1228–1232 BGB",
    authorityCases ++ collateralCases⟩

end GermanLegalLean.BGB.OrdinaryPledgeSaleAuthority
