import GermanLegalLean.Statutes.BGB.LeaseUseExpensesAndThirdParty
import GermanLegalLean.Statutes.BGB.AssignmentDebtorProtection

namespace GermanLegalLean.BGB.LeaseRemovalAndSubletting

open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseUseExpensesAndThirdParty (Fixture ThirdUseRef ThirdUsePlan PermitDossier permissionRules fixtureSource)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev removalPaymentSource := "bgb.552.1.1.actual-adequate-payment-can-avert-removal"
abbrev removalInterestSource := "bgb.552.1.1.legitimate-removal-interest-prevents-aversion"
abbrev exclusionSource := "bgb.552.2.1.exclusion-requires-adequate-contractual-compensation"
abbrev authorizeSource := "bgb.553.1.1.entitlement-for-later-legitimate-interest-in-partial-use"
abbrev personalSource := "bgb.553.1.2.important-reason-in-the-third-party"
abbrev populationSource := "bgb.553.1.2.excessive-occupancy"
abbrev otherGroundSource := "bgb.553.1.2.other-unreasonable-burden"
abbrev increaseSource := "bgb.553.2.1.permission-may-depend-on-assent-to-adequate-increase"
abbrev deviationSource := "bgb.553.3.1.adverse-deviation-is-ineffective"

private def fact (src label : String) (value : Evidence) : Guard := .fact label value [src]
private def gap (src label : String) : Guard := fact src label .unknown
private def alternative (src label : String) (qualification : Evidence) : Guard :=
  .deny (fact src label (if qualification == .no then .unknown else qualification))

private def emit (id : String) (refs : List String) (subject outcome : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨"lease-removal-subletting-" ++ id, refs, subject, outcome, g, if g.established then time else none⟩

private def observed (event : Occurrence) (time : Tick) (src label : String) : Guard :=
  match event.established with
  | .yes => if event.name.isEmpty then gap src (label ++ " · Ereignisbezeichnung")
    else event.observed time label [src]
  | e => fact src label e

private def contractAt (l : LeaseContext) (t : Tick) (src : String) : Guard :=
  match l.formation.established with
  | .yes => l.contract t src
  | e => fact src "Maßgeblicher Vertragsschluss für genau dieses Mietverhältnis" e

/-- Routes used only for the corresponding application of § 552 Abs. 1. -/
inductive RemovalRoute where
  | ordinary
  | parcel
  | nonResidentialRooms (appliesUnder578Abs2 : Evidence)
  | providerRooms (appliesUnder578Abs3AtThisTime : Evidence)
  | unknown | disputed
  deriving Repr

def RemovalRoute.paymentScope (route : RemovalRoute) (l : LeaseContext) : Guard :=
  let src := removalPaymentSource
  match route with
  | .ordinary => l.residential src
  | .parcel => alternative src "Es ist nur ein Grundstück vermietet und die Verweisung in § 578 Abs. 1 erfasst § 552 nicht"
      (if l.kind == .otherProperty then l.identifiedKind else .unknown)
  | .nonResidentialRooms qualified => .all [
      (match l.kind with
       | .nonResidentialRooms => fact src "Das konkrete Mietverhältnis betrifft Nichtwohnräume" l.identifiedKind
       | .residential | .otherProperty => alternative src "Diese Akte belegt einen anderen Mietgegenstand" l.identifiedKind
       | .unresolved => gap src "Rechtliche Einordnung der Mietsache als Raum"
       | .disputed => fact src "Rechtliche Einordnung der Mietsache als Raum ist streitig" .disputed),
      fact src "§ 578 Abs. 2 Satz 1 ist auf das Mietverhältnis im geprüften Zeitraum anwendbar" qualified]
  | .providerRooms qualified => .all [
      (match l.kind with
       | .nonResidentialRooms => fact src "Die konkret angemietete Sache sind rechtlich eingeordnete Räume" l.identifiedKind
       | .residential => fact src "Einordnung als unmittelbare Wohnraummiete und Anwendbarkeit der Trägerverweisung"
          (if l.identifiedKind == .yes && qualified == .yes then .disputed else .unknown)
       | .otherProperty => alternative src "Die bezeichnete Mietsache besteht aus bloßem Grundstück und ist kein Raum" l.identifiedKind
       | .unresolved => gap src "Für die Trägeranmietung einschlägige eingeordnete Räume"
       | .disputed => fact src "Rechtliche Einordnung der bei der Trägeranmietung bezeichneten Räume ist streitig" .disputed),
      fact src "Für diese Trägeranmietung zu dringendem Wohnbedarf greift § 578 Abs. 3 Satz 1 zeitlich und sachlich" qualified]
  | .unknown => gap src "Unmittelbare Geltung als Wohnraummiete oder entsprechend anwendbare Raumvermietung"
  | .disputed => fact src "Geltungsroute des § 552 Abs. 1 ist streitig" .disputed

def RemovalRoute.exclusionScope (route : RemovalRoute) (l : LeaseContext) : Guard :=
  let src := exclusionSource
  match route with
  | .ordinary | .parcel | .nonResidentialRooms _ => l.residential src
  | .providerRooms qualified =>
    if l.kind == .residential && l.identifiedKind == .yes && qualified == .yes then
      fact src "Einordnung als unmittelbare Wohnraummiete und Anwendbarkeit der Trägerverweisung widersprechen sich" .disputed
    else l.residential src
  | .unknown => gap src "Geltung des § 552 Abs. 2 für genau das unmittelbar erfasste Wohnraummietverhältnis"
  | .disputed => fact src "Geltungsroute des § 552 Abs. 2 ist streitig" .disputed

structure RemovalInterest where
  lease : LeaseRef
  facility : String
  reviewedAt : Tick
  legitimateInterestInRemovingThisFixture : Evidence := .unknown
  deriving Repr

structure RemovalReview where
  lease : LeaseContext
  fixture : Fixture
  reviewedAt : Tick
  route : RemovalRoute
  tenantInterest : Option RemovalInterest := none
  exerciseStillPreventable : Evidence := .unknown
  deriving Repr

def RemovalReview.interest (r : RemovalReview) : Guard :=
  let src := removalInterestSource
  match r.tenantInterest with
  | some i =>
    if i.lease != r.lease.key || i.facility != r.fixture.facilityId || i.reviewedAt != r.reviewedAt then
      gap src "Interessenprüfung zum Mieter genau dieser Einrichtung und zu diesem Zeitpunkt"
    else fact src "Der Mieter hat ein rechtlich berechtigtes Interesse, gerade diese Einrichtung wegzunehmen"
      i.legitimateInterestInRemovingThisFixture
  | none => gap src "Rechtliche Beurteilung des Interesses des Mieters an der Wegnahme dieser Einrichtung"

def RemovalReview.base (r : RemovalReview) : Guard :=
  let src := removalPaymentSource
  let installation := observed r.fixture.installed r.reviewedAt fixtureSource "Diese Einrichtung wurde tatsächlich angebracht"
  .all [r.route.paymentScope r.lease,
    contractAt r.lease r.reviewedAt src,
    installation,
    if r.lease.formation.established == .yes && r.fixture.installed.established == .yes then
      r.fixture.removalRight r.lease r.reviewedAt else .top]

def RemovalReview.mayAvert (r : RemovalReview) : Guard := .all [r.base, .deny r.interest,
  fact removalPaymentSource "Die Ausübung dieses zulässigen Wegnahmerechts kann beim bezeichneten Vorgang rechtlich noch abgewendet werden"
    r.exerciseStillPreventable]

structure CompensationPayment where
  lease : LeaseRef
  facility : String
  payer : String
  beneficiary : String
  paid : Occurrence
  cents : Datum Nat := .unknown
  actualPaymentOfThisCompensation : Evidence := .unknown
  amountLegallyAdequate : Evidence := .unknown
  deriving Repr

def CompensationPayment.averts (p : CompensationPayment) (r : RemovalReview) : Guard :=
  let src := removalPaymentSource
  if p.lease != r.lease.key || p.facility != r.fixture.facilityId || p.payer != r.lease.key.landlord ||
      p.beneficiary != r.lease.key.tenant then
    gap src "Geldzahlung zur Entschädigung zwischen den Beteiligten für genau diese Einrichtung"
  else .all [r.mayAvert,
    observed p.paid r.reviewedAt src "Entschädigung ist beim bezeichneten Vorgang tatsächlich gezahlt",
    (match p.paid.established with
     | .yes => .check "Berechtigtes Interesse und mögliche Abwendung sind bei der konkreten Zahlung geprüft"
       (p.paid.atTime == r.reviewedAt)
     | _ => .top),
    p.cents.checked "Als Entschädigung bezahlter Betrag in Cent" [src] fun cents =>
      .check "Es ist ein positiver Betrag bezahlt" (cents > 0),
    fact src "Die konkret bezeichnete Zahlung erbringt die rechtlich einschlägige Entschädigung dieses Mieters"
      p.actualPaymentOfThisCompensation,
    fact src "Der gezahlte Entschädigungsbetrag ist für die durch die Abwendung betroffene Einrichtung angemessen"
      p.amountLegallyAdequate]

def RemovalReview.findings (r : RemovalReview) (payment : Option CompensationPayment) : List (Branch String) :=
  let subject := r.lease.key.subject ++ " · " ++ r.fixture.facilityId
  let effect := match payment with
    | some p => p.averts r
    | none => .all [r.mayAvert, gap removalPaymentSource "Tatsächliche Zahlung der angemessenen Entschädigung"]
  [emit "552-payment-can-avert-removal" [removalPaymentSource, removalInterestSource, fixtureSource] subject
      "Der Vermieter kann die Ausübung dieses Wegnahmerechts durch Zahlung einer angemessenen Entschädigung abwenden."
      r.mayAvert (some r.reviewedAt),
   emit "552-tenant-interest-bars-aversion" [removalInterestSource, fixtureSource] subject
      "Das berechtigte Interesse des Mieters an der konkreten Wegnahme sperrt die Abwendung nach § 552 Abs. 1."
      (.all [r.base,r.interest]) (some r.reviewedAt),
   emit "552-payment-has-averted-removal" [removalPaymentSource,removalInterestSource,fixtureSource] subject
      "Die Zahlung der angemessenen Entschädigung hat die Ausübung dieses Wegnahmerechts beim geprüften Vorgang abgewendet."
      effect (some r.reviewedAt)]

structure RemovalExclusion where
  lease : LeaseRef
  facility : String
  term : String
  assessedAt : Tick
  agreementExcludesThisRemovalRight : Evidence := .unknown
  agreementProvidesLegallyAdequateBalance : Evidence := .unknown
  deriving Repr

def RemovalExclusion.applies (e : RemovalExclusion) (r : RemovalReview) : Guard :=
  let src := exclusionSource
  if e.lease != r.lease.key || e.facility != r.fixture.facilityId || e.assessedAt != r.reviewedAt || e.term.isEmpty then
    gap src "Ausgeschlossener Rechtsumfang und rechtlich einschlägige Vereinbarung zu dieser Einrichtung"
  else .all [r.route.exclusionScope r.lease,
    contractAt r.lease e.assessedAt src,
    fact src "Eine konkrete Vereinbarung schließt das Wegnahmerecht für diese Einrichtung aus"
      e.agreementExcludesThisRemovalRight]

def RemovalExclusion.findings (e : RemovalExclusion) (r : RemovalReview) : List (Branch String) :=
  let src := exclusionSource
  let subject := r.lease.key.subject ++ " · " ++ r.fixture.facilityId ++ " · " ++ e.term
  let balance := fact src "Die Vereinbarung sieht für diesen Ausschluss einen angemessenen Ausgleich vor"
    e.agreementProvidesLegallyAdequateBalance
  [emit "552-contractual-exclusion-fails-without-adequate-balance" [src] subject
      "Die Ausschlussvereinbarung ist nach § 552 Abs. 2 mangels vorgesehenen angemessenen Ausgleichs unwirksam."
      (.all [e.applies r,.deny balance]) (some r.reviewedAt),
   emit "552-contractual-exclusion-clears-this-validity-requirement" [src] subject
      "Der vorgesehene angemessene Ausgleich erfüllt die notwendige Wirksamkeitsvoraussetzung des § 552 Abs. 2."
      (.all [e.applies r,balance]) (some r.reviewedAt)]

inductive ResidentialExtent where
  | part (provedPartOfTheDwelling : Evidence)
  | whole (provedTransferOfWholeDwelling : Evidence)
  | unknown | disputed
  deriving Repr

def ResidentialExtent.partialUse : ResidentialExtent → Guard
  | .part e => fact authorizeSource "Der bezeichnete Nutzungsumfang betrifft rechtlich einen Teil des Wohnraums" e
  | .whole e => alternative authorizeSource "Das Vorhaben überlässt den gesamten Wohnraum" e
  | .unknown => gap authorizeSource "Abgrenzung zwischen Teilüberlassung und Überlassung der gesamten Wohnung"
  | .disputed => fact authorizeSource "Reichweite der Überlassung ist streitig" .disputed

structure ThirdUseInterest where
  useRef : ThirdUseRef
  arose : Occurrence
  reviewedAt : Tick
  orderAfterContractAtCommonTick : Evidence := .unknown
  legitimateInterestInThisPartialUseAtReview : Evidence := .unknown
  deriving Repr

def ThirdUseInterest.laterLegitimate (i : ThirdUseInterest) (p : ThirdUsePlan) (l : LeaseContext)
    (t : Tick) : Guard :=
  let src := authorizeSource
  if i.useRef != p.ref || i.reviewedAt != t then
    gap src "Entstehung und Bewertung des berechtigten Interesses zur genau bezeichneten Teilüberlassung"
  else .all [observed i.arose t src "Das Interesse ist in der konkreten Lage bis zur Prüfung tatsächlich entstanden",
    (if i.arose.established == .yes && l.formation.established == .yes then
      AssignmentDebtorProtection.precedes l.formation.atTime i.arose.atTime i.orderAfterContractAtCommonTick
        "Das Interesse an dieser Teilüberlassung entstand nach Abschluss des Mietvertrags" src else .top),
    fact src "Das entstandene Interesse des Mieters an genau dieser Teilüberlassung ist im Prüfzeitpunkt berechtigt"
      i.legitimateInterestInThisPartialUseAtReview]

structure IncreaseProposal where
  useRef : ThirdUseRef
  reviewedAt : Tick
  proposal : String
  increaseCents : Datum Nat := .unknown
  adequateIncreaseMakesThisUseReasonable : Evidence := .unknown
  deriving Repr

def IncreaseProposal.adequate (i : IncreaseProposal) (p : ThirdUsePlan) (t : Tick) : Guard :=
  let src := increaseSource
  if i.useRef != p.ref || i.reviewedAt != t || i.proposal.isEmpty then
    gap src "Bezeichnete, dieser Teilüberlassung zugeordnete Mieterhöhung"
  else .all [i.increaseCents.checked "Vorgeschlagene Mieterhöhung in Cent" [src] fun cents =>
      .check "Der Vorschlag bezeichnet einen positiven Erhöhungsbetrag" (cents > 0),
    fact src "Gerade diese Erhöhung ist angemessen und macht die konkret geprüfte Teilüberlassung zumutbar"
      i.adequateIncreaseMakesThisUseReasonable]

inductive Reasonableness where
  | withoutIncrease (legallyReasonableWithoutIncrease : Evidence)
  | onlyWithIncrease (requiresLegallyAdequateIncrease : Evidence) (proposal : Option IncreaseProposal := none)
  | otherwiseUnreasonable (concreteReason : String) (legallyUnreasonableForThisOtherReason : Evidence)
  | unknown | disputed
  deriving Repr

structure SublettingObstacles where
  useRef : ThirdUseRef
  reviewedAt : Tick
  importantReasonInThisPerson : Evidence := .unknown
  wouldCauseOvercrowding : Evidence := .unknown
  reasonableness : Reasonableness := .unknown
  deriving Repr

def SublettingObstacles.bound (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Bool :=
  o.useRef == p.ref && o.reviewedAt == t

def SublettingObstacles.personal (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Guard :=
  if !o.bound p t then gap personalSource "Beurteilung eines wichtigen Grundes in genau dieser Drittperson"
  else fact personalSource "In der Person des für diese Teilüberlassung bezeichneten Dritten liegt ein wichtiger Grund"
    o.importantReasonInThisPerson

def SublettingObstacles.population (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Guard :=
  if !o.bound p t then gap populationSource "Beleg zur Belegung mit der konkret geplanten Drittperson und Nutzung"
  else fact populationSource "Bei der konkret geprüften Überlassung würde der Wohnraum übermäßig belegt"
    o.wouldCauseOvercrowding

def SublettingObstacles.otherGround (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Guard :=
  let src := otherGroundSource
  if !o.bound p t then gap src "Zumutbarkeitsprüfung genau dieser Drittüberlassung"
  else match o.reasonableness with
  | .withoutIncrease e => alternative src "Die Teilüberlassung ist ohne Erhöhung zumutbar" e
  | .onlyWithIncrease e _ => alternative src "Die Teilüberlassung ist bei einer angemessenen Erhöhung zumutbar" e
  | .otherwiseUnreasonable reason e =>
    if reason.isEmpty then gap src "Bezeichnung eines sonstigen einschlägigen Unzumutbarkeitsgrundes"
    else fact src s!"Die Teilüberlassung bleibt aus diesem Grund unzumutbar ({reason})"
      (if e == .no then .unknown else e)
  | .unknown => gap src "Sonstige rechtlich erhebliche Unzumutbarkeit der Teilüberlassung"
  | .disputed => fact src "Die Zumutbarkeit der Teilüberlassung ist streitig" .disputed

def SublettingObstacles.noIncreaseNeeded (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Guard :=
  let src := increaseSource
  if !o.bound p t then gap src "Zumutbarkeit ohne Mieterhöhung für die Teilüberlassung und den Zeitpunkt"
  else match o.reasonableness with
  | .withoutIncrease e => fact src "Die Teilüberlassung ist dem Vermieter ohne Erhöhung der Miete zuzumuten" e
  | .onlyWithIncrease e _ => alternative src "Die Überlassung ist nur bei einer angemessenen Erhöhung der Miete zumutbar" e
  | .otherwiseUnreasonable reason e =>
    if reason.isEmpty then gap src "Sonstiger einschlägiger Unzumutbarkeitsgrund"
    else alternative src s!"Die Teilüberlassung bleibt aus diesem Grund unzumutbar ({reason})" e
  | .unknown => gap src "Zumutbarkeit der Teilüberlassung ohne Erhöhung"
  | .disputed => fact src "Zumutbarkeit ohne Erhöhung ist streitig" .disputed

def SublettingObstacles.increaseCondition (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Guard :=
  let src := increaseSource
  if !o.bound p t then gap src "Rechtliche Notwendigkeit und Angemessenheit der Erhöhung für dieses Überlassungsvorhaben"
  else match o.reasonableness with
  | .withoutIncrease e => alternative src "Die Teilüberlassung ist ohnehin zumutbar" e
  | .onlyWithIncrease e _ => fact src "Die Teilüberlassung ist nur bei angemessener Erhöhung der Miete zumutbar" e
  | .otherwiseUnreasonable reason e =>
    if reason.isEmpty then gap src "Fortbestehender sonstiger Unzumutbarkeitsgrund"
    else alternative src s!"Der Unzumutbarkeitsgrund bleibt trotz erhöhter Miete bestehen ({reason})" e
  | .unknown => gap src "Zumutbarkeit der Überlassung allein bei angemessener Erhöhung"
  | .disputed => fact src "Erforderlichkeit einer angemessenen Erhöhung ist streitig" .disputed

def SublettingObstacles.mayRequireIncrease (o : SublettingObstacles) (p : ThirdUsePlan) (t : Tick) : Guard :=
  let proposal := match o.reasonableness with
    | .onlyWithIncrease _ (some i) => i.adequate p t
    | _ => gap increaseSource "Konkrete angemessene Erhöhung, bei der die Überlassung zumutbar ist"
  .all [o.increaseCondition p t,proposal]

structure SublettingReview where
  lease : LeaseContext
  plan : ThirdUsePlan
  reviewedAt : Tick
  extent : ResidentialExtent
  interest : Option ThirdUseInterest := none
  obstacles : Option SublettingObstacles := none
  withinTheContractualRentalRight : Evidence := .unknown
  deriving Repr

def SublettingReview.basis (r : SublettingReview) : Guard :=
  let src := authorizeSource
  let l := r.lease
  let p := r.plan
  .all [contractAt l r.reviewedAt src,l.residential src,
    .check "Geprüfter Dritter und beabsichtigte Gebrauchseinräumung sind demselben Wohnraummietvertrag zugeordnet"
      (p.ref.lease == l.key && p.intendedBy == l.key.tenant && !p.ref.id.isEmpty && !p.ref.user.isEmpty &&
        p.ref.user != l.key.tenant && p.ref.user != l.key.landlord && !p.ref.grantedExtent.isEmpty),
    fact src "Das Vorhaben ist rechtlich eine Gebrauchsüberlassung an einen Dritten" p.substantiveLegalThirdPartyUse,
    fact src "Die geplante Nutzung betrifft den Zeitpunkt und den Umfang eines bestehenden vertraglichen Mietgebrauchsrechts"
      r.withinTheContractualRentalRight,
    r.extent.partialUse,
    (match r.interest with
     | some i => i.laterLegitimate p l r.reviewedAt
     | none => gap src "Rechtlich berechtigtes Interesse an dieser Teilüberlassung und dessen Entstehung nach Vertragsschluss")]

private def SublettingReview.obstacleGuard (r : SublettingReview) (src description : String)
    (check : SublettingObstacles → ThirdUsePlan → Tick → Guard) : Guard :=
  match r.obstacles with
  | some o => check o r.plan r.reviewedAt
  | none => gap src description

def SublettingReview.findings (r : SublettingReview) : List (Branch String) :=
  let subject := r.lease.key.subject ++ " · " ++ r.plan.ref.user ++ " · " ++ r.plan.ref.grantedExtent
  let base := r.basis
  let personal := r.obstacleGuard personalSource "Prüfung eines wichtigen Grundes in der Drittperson" SublettingObstacles.personal
  let population := r.obstacleGuard populationSource "Prüfung der möglichen Überbelegung" SublettingObstacles.population
  let other := r.obstacleGuard otherGroundSource "Prüfung sonstiger Unzumutbarkeit" SublettingObstacles.otherGround
  let unhindered := Guard.all [base,.deny personal,.deny population,.deny other]
  let noIncrease := r.obstacleGuard increaseSource "Zumutbarkeit ohne Mieterhöhung" SublettingObstacles.noIncreaseNeeded
  let conditional := r.obstacleGuard increaseSource "Zumutbarkeit allein bei angemessener Erhöhung" SublettingObstacles.increaseCondition
  let withIncrease := r.obstacleGuard increaseSource "Zumutbarkeit allein bei angemessener Erhöhung" SublettingObstacles.mayRequireIncrease
  let time := some r.reviewedAt
  [emit "553-tenant-can-demand-permission-without-increase" [authorizeSource,personalSource,populationSource,otherGroundSource,increaseSource] subject
      "Der Mieter kann die Erlaubnis zur konkret bezeichneten Teilüberlassung ohne Zustimmung zu einer Mieterhöhung verlangen."
      (.all [unhindered,noIncrease]) time,
   emit "553-personal-reason-excludes-entitlement" [personalSource,authorizeSource] subject
      "Ein wichtiger Grund in der Person des Dritten schließt den Anspruch auf Erlaubnis zu dieser Teilüberlassung aus."
      (.all [base,personal]) time,
   emit "553-overoccupancy-excludes-entitlement" [populationSource,authorizeSource] subject
      "Die durch die geplante Teilüberlassung entstehende Überbelegung schließt den Anspruch auf Erlaubnis aus."
      (.all [base,population]) time,
   emit "553-other-unreasonableness-excludes-entitlement" [otherGroundSource,authorizeSource] subject
      "Der belegte sonstige Unzumutbarkeitsgrund schließt den Anspruch auf diese Erlaubnis aus."
      (.all [base,other]) time,
   emit "553-landlord-may-in-principle-require-an-adequate-increase" [increaseSource,authorizeSource,personalSource,populationSource,otherGroundSource] subject
      "Der Vermieter kann die Erlaubnis dem Grunde nach vom Einverständnis mit einer angemessenen Mieterhöhung abhängig machen."
      (.all [unhindered,conditional]) time,
   emit "553-landlord-may-condition-permission-on-rent-increase-assent" [increaseSource,authorizeSource,personalSource,populationSource,otherGroundSource] subject
      "Der Vermieter kann die Erlaubnis zu dieser Teilüberlassung vom Einverständnis des Mieters mit der bezeichneten angemessenen Mieterhöhung abhängig machen."
      (.all [unhindered,withIncrease]) time]

structure SublettingDeviation where
  lease : LeaseRef
  term : String
  assessedAt : Tick
  legallyAgreedTerm : Evidence := .unknown
  deviatesFromSection553ToTenantsDisadvantage : Evidence := .unknown
  deriving Repr

def SublettingDeviation.ineffectiveness (e : SublettingDeviation) (l : LeaseContext) (t : Tick) : Branch String :=
  let src := deviationSource
  let subject := l.key.subject ++ " · " ++ e.term
  let guard := if e.lease != l.key || e.assessedAt != t || e.term.isEmpty then
    gap src "Gesondert bezeichnete Vereinbarung über genau diesen Wohnraummietvertrag und Prüfzeitpunkt"
  else .all [contractAt l t src,l.residential src,
    fact src "Die konkret geprüfte Klausel ist als Vereinbarung dieses Mietverhältnisses belegt" e.legallyAgreedTerm,
    fact src "Die Klausel weicht von § 553 zum Nachteil des Mieters ab" e.deviatesFromSection553ToTenantsDisadvantage]
  emit "553-adverse-subletting-agreement-is-ineffective" [src] subject
    "Die zum Nachteil des Mieters von § 553 abweichende Vereinbarung ist nach Absatz 3 unwirksam." guard (some t)

namespace Examples

private def event (name : String) (time : Tick) : Occurrence := ⟨name,time,.yes⟩

private def homeKey : LeaseRef := ⟨"Wohnraummietvertrag H72","Wohnung am Rosenweg","Vermieterin Anna","Mieter Luan"⟩
private def home : LeaseContext :=
  ⟨homeKey,event "Rechtlich einschlägiger Vertragsschluss" 10,⟨20,some 100,110,.yes⟩,110,.residential,.yes,.yes,.yes⟩

private def fixtureFor (l : LeaseContext) : Fixture :=
  ⟨l.key,"Ladenregal F7",l.key.tenant,event "Mieter bringt dieses abnehmbare Möbel an" 35,.yes,.yes⟩

private def removalFor (l : LeaseContext) (route : RemovalRoute) : RemovalReview :=
  let fixture := fixtureFor l
  ⟨l,fixture,50,route,some ⟨l.key,fixture.facilityId,50,.no⟩,.yes⟩

private def removal := removalFor home .ordinary

private def withInterest : RemovalReview :=
  { removal with tenantInterest := some ⟨homeKey,removal.fixture.facilityId,50,.yes⟩ }

private def compensationFor (r : RemovalReview) : CompensationPayment :=
  ⟨r.lease.key,r.fixture.facilityId,r.lease.key.landlord,r.lease.key.tenant,
    event "Vermieterin entrichtet die vollständige angemessene Entschädigung an den Mieter" 50,.found 27500,.yes,.yes⟩

private def compensation := compensationFor removal

private def offerOnly : CompensationPayment :=
  { compensation with paid := ⟨"Nur angebotener Geldbetrag",50,.no⟩, actualPaymentOfThisCompensation := .no }

private def workshopKey : LeaseRef := ⟨"Mietvertrag W81","Gewerbewerkstatt","Vermieter Jo","Mieterin Ada"⟩
private def workshop : LeaseContext := { home with key := workshopKey, kind := .nonResidentialRooms }
private def commercial := removalFor workshop (.nonResidentialRooms .yes)

private def providerLease : LeaseContext :=
  { workshop with key := ⟨"Trägeranmietung T33","Räume für dringenden Wohnbedarf","Vermieter Efe","Anerkannter Wohlfahrtsträger"⟩ }
private def byProvider := removalFor providerLease (.providerRooms .yes)

private def plot : LeaseContext :=
  { home with
    key := ⟨"Grundstücksmiete G22","Unbebautes Grundstück","Vermieter Alex","Mieterin Freni"⟩
    kind := .otherProperty }
private def plotRemoval := removalFor plot .parcel

private def excludingTerm (r : RemovalReview) (balance : Evidence) : RemovalExclusion :=
  ⟨r.lease.key,r.fixture.facilityId,"Einzelbestimmung zum Ausschluss des Wegnahmerechts",50,.yes,balance⟩

private def intendedUse : ThirdUsePlan :=
  ⟨⟨homeKey,"Drittgebrauch an Zimmer P3","Kian","Zimmer zum Innenhof mit Mitnutzung des Flurs"⟩,homeKey.tenant,.yes,.yes⟩

private def ordinaryObstacles : SublettingObstacles := ⟨intendedUse.ref,55,.no,.no,.withoutIncrease .yes⟩

private def laterInterest : ThirdUseInterest :=
  ⟨intendedUse.ref,event "Rechtlich zugeordnetes Interesse an der Teilüberlassung entsteht" 16,55,.unknown,.yes⟩

private def sublet : SublettingReview :=
  ⟨home,intendedUse,55,.part .yes,some laterInterest,some ordinaryObstacles,.yes⟩

private def beforeTerm : SublettingReview :=
  { sublet with
    reviewedAt := 18
    interest := some { laterInterest with reviewedAt := 18 }
    obstacles := some { ordinaryObstacles with reviewedAt := 18 } }

private def previouslyKnown : SublettingReview :=
  { sublet with interest := some { laterInterest with arose := event "Interesse besteht bereits vor Vertragsschluss" 9 } }

private def sameTick (ordered : Evidence) : SublettingReview :=
  { sublet with interest := some { laterInterest with
      arose := event "Beginn am Tag des Vertragsschlusses" 10
      orderAfterContractAtCommonTick := ordered } }

private def atOtherInterest (r : SublettingReview) : SublettingReview :=
  { r with interest := some { laterInterest with useRef := { intendedUse.ref with user := "Dritte Person" } } }

private def obstacles (reasons : SublettingObstacles) : SublettingReview := { sublet with obstacles := some reasons }

private def proposedIncrease : IncreaseProposal :=
  ⟨intendedUse.ref,55,"Begründeter Zuschlag für die konkret geplante Drittüberlassung",.found 1800,.yes⟩

private def onlyIf (proposal : Option IncreaseProposal) : SublettingReview :=
  obstacles { ordinaryObstacles with reasonableness := .onlyWithIncrease .yes proposal }

private def withoutPermit : PermitDossier := ⟨intendedUse.ref,55,[],.yes⟩

private def tenantDisadvantage : SublettingDeviation :=
  ⟨homeKey,"Vereinbarte Klausel schließt jede Teilüberlassung an Dritte aus",55,.yes,.yes⟩

private def paymentEffect := "lease-removal-subletting-552-payment-has-averted-removal"
private def possiblePayment := "lease-removal-subletting-552-payment-can-avert-removal"
private def interestProtection := "lease-removal-subletting-552-tenant-interest-bars-aversion"
private def failsExclusion := "lease-removal-subletting-552-contractual-exclusion-fails-without-adequate-balance"
private def exclusionRequirement := "lease-removal-subletting-552-contractual-exclusion-clears-this-validity-requirement"
private def simpleClaim := "lease-removal-subletting-553-tenant-can-demand-permission-without-increase"
private def importantReason := "lease-removal-subletting-553-personal-reason-excludes-entitlement"
private def overcrowding := "lease-removal-subletting-553-overoccupancy-excludes-entitlement"
private def remainingBurden := "lease-removal-subletting-553-other-unreasonableness-excludes-entitlement"
private def abstractCondition := "lease-removal-subletting-553-landlord-may-in-principle-require-an-adequate-increase"
private def specifiedCondition := "lease-removal-subletting-553-landlord-may-condition-permission-on-rent-increase-assent"

private def supported (findings : List (Branch String)) (id : String) : Bool :=
  ((findings.find? (·.id == id)).map (·.supported)).getD false

private def refuted (findings : List (Branch String)) (id : String) : Bool :=
  ((findings.find? (·.id == id)).map (·.guard.established false)).getD false

private def stillOpen (findings : List (Branch String)) (id : String) : Bool :=
  (findings.find? (·.id == id)).isSome && !supported findings id && !refuted findings id

theorem paymentNeedsTheExactExerciseAndAbsentTenantInterest :
    supported (removal.findings (some compensation)) paymentEffect = true ∧
    supported (removal.findings none) possiblePayment = true ∧
    stillOpen (removal.findings none) paymentEffect = true ∧
    refuted (removal.findings (some offerOnly)) paymentEffect = true ∧
    supported (withInterest.findings (some compensation)) interestProtection = true ∧
    refuted (withInterest.findings (some compensation)) paymentEffect = true ∧
    stillOpen (removal.findings (some { compensation with facility := "Andere Einrichtung" })) paymentEffect = true ∧
    refuted (({ removal with exerciseStillPreventable := .no } : RemovalReview).findings (some compensation)) paymentEffect = true := by decide

theorem correspondenceCoversPaymentAndLeavesResidentialClauseRuleDistinct :
    supported (commercial.findings (some (compensationFor commercial))) paymentEffect = true ∧
    supported (byProvider.findings (some (compensationFor byProvider))) paymentEffect = true ∧
    refuted (plotRemoval.findings (some (compensationFor plotRemoval))) paymentEffect = true ∧
    refuted ((excludingTerm commercial .no).findings commercial) failsExclusion = true ∧
    supported ((excludingTerm removal .no).findings removal) failsExclusion = true ∧
    supported ((excludingTerm removal .yes).findings removal) exclusionRequirement = true ∧
    stillOpen ((excludingTerm removal .unknown).findings removal) exclusionRequirement = true := by decide

theorem aClaimCanAriseBeforeHandoverButRequiresLaterInterestInPartialUse :
    supported sublet.findings simpleClaim = true ∧
    supported beforeTerm.findings simpleClaim = true ∧
    refuted previouslyKnown.findings simpleClaim = true ∧
    refuted (({ sublet with extent := .whole .yes } : SublettingReview).findings) simpleClaim = true ∧
    stillOpen (sameTick .unknown).findings simpleClaim = true ∧
    refuted (sameTick .no).findings simpleClaim = true ∧
    supported (sameTick .yes).findings simpleClaim = true ∧
    stillOpen (atOtherInterest sublet).findings simpleClaim = true := by decide

theorem eachStatutoryObstacleSeparatelyPreventsTheClaim :
    let personalBlock := obstacles { ordinaryObstacles with importantReasonInThisPerson := .yes }
    let populous := obstacles { ordinaryObstacles with wouldCauseOvercrowding := .yes }
    let persistence := obstacles { ordinaryObstacles with reasonableness := .otherwiseUnreasonable "Anderer qualifizierter Grund R17" .yes }
    let unresolved := obstacles { ordinaryObstacles with wouldCauseOvercrowding := .unknown }
    supported personalBlock.findings importantReason = true ∧ refuted personalBlock.findings simpleClaim = true ∧
    supported populous.findings overcrowding = true ∧ refuted populous.findings simpleClaim = true ∧
    supported persistence.findings remainingBurden = true ∧ refuted persistence.findings simpleClaim = true ∧
    stillOpen unresolved.findings simpleClaim = true ∧ stillOpen unresolved.findings overcrowding = true := by decide

theorem aPossibleRentConditionAndActualPermissionRequireDifferentFacts :
    let conditional := onlyIf (some proposedIncrease)
    let unresolvedAmount := onlyIf (some { proposedIncrease with increaseCents := .unknown })
    let unreasonableAmount := onlyIf (some { proposedIncrease with adequateIncreaseMakesThisUseReasonable := .no })
    let permitReview := permissionRules intendedUse home withoutPermit 55
    supported conditional.findings specifiedCondition = true ∧
    supported unresolvedAmount.findings abstractCondition = true ∧
    stillOpen unresolvedAmount.findings specifiedCondition = true ∧
    refuted unreasonableAmount.findings specifiedCondition = true ∧
    refuted conditional.findings simpleClaim = true ∧
    supported permitReview "lease-use-540-third-party-use-without-permission-is-unauthorised" = true := by decide

theorem adverseAgreementNeedsLegalDisadvantageForThisLease :
    let neutral := { tenantDisadvantage with deviatesFromSection553ToTenantsDisadvantage := .no }
    let separateLease := { tenantDisadvantage with lease := workshopKey }
    (tenantDisadvantage.ineffectiveness home 55).supported = true ∧
    (neutral.ineffectiveness home 55).guard.established false = true ∧
    stillOpen [separateLease.ineffectiveness home 55] "lease-removal-subletting-553-adverse-subletting-agreement-is-ineffective" = true := by decide

private def demo (id description : String) (time : Tick) (findings : List (Branch String))
    (issues : List String := []) : PackageCase := ⟨"LS-" ++ id,description,findings,some time,[],issues⟩

private def removalDemo (id description : String) (review : RemovalReview) (paid : Option CompensationPayment) : PackageCase :=
  demo id description review.reviewedAt (review.findings paid)

private def exclusionDemo (id description : String) (review : RemovalReview) (balance : Evidence) : PackageCase :=
  demo id description review.reviewedAt ((excludingTerm review balance).findings review)

private def sublettingDemo (id description : String) (review : SublettingReview) : PackageCase :=
  demo id description review.reviewedAt review.findings

def cases : List PackageCase := [
  removalDemo "ENTSCHAEDIGUNG-GEZAHLT" "Der Mieter hat das Regal in der Wohnung angebracht. Die Vermieterin zahlt beim geprüften Vorgang 275 EUR als ausdrücklich angemessene Entschädigung. Ein berechtigtes Wegnahmeinteresse besteht nach der Akte ausdrücklich nicht." removal (some compensation),
  removalDemo "ENTSCHAEDIGUNG-NUR-ANGEBOTEN" "Die Vermieterin kann das Wegnahmerecht durch geeignete Zahlung abwenden. Sie hat einen Betrag bisher lediglich angeboten. Ein belegter Abwendungserfolg fehlt." removal (some offerOnly),
  removalDemo "WEGNAHMEINTERESSE" "Der Mieter hat ein rechtlich berechtigtes Interesse, genau das Regal selbst wegzunehmen. Die Zahlung beseitigt das Interesse beim konkret geprüften Vorgang nicht." withInterest (some compensation),
  removalDemo "WEGNAHMEINTERESSE-OFFEN" "Die Höhe und Zahlung der Entschädigung stehen fest. Die Bewertung des Mieterinteresses an gerade dieser Einrichtung steht aus." { removal with tenantInterest := none } (some compensation),
  removalDemo "GEWERBERAUM-ENTSPRECHEND" "Die Einrichtung befindet sich in einer Gewerbewerkstatt. § 578 Abs. 2 Satz 1 ist als Anwendungsgrundlage festgestellt. Die rechtlich angemessene Entschädigung wurde bezahlt." commercial (some (compensationFor commercial)),
  removalDemo "TRAEGER-ENTSPRECHEND" "Ein anerkannter Wohlfahrtsträger hat Räume für dringenden Wohnbedarf angemietet. Die Anwendbarkeit des § 578 Abs. 3 Satz 1 ist für den Zeitbezug festgestellt. Er erhält die rechtlich angemessene Zahlung für die fest verbundene Einrichtung." byProvider (some (compensationFor byProvider)),
  removalDemo "GRUNDSTUECK-OHNE-VERWEIS" "Ein unbebautes Grundstück ist vermietet. Die Grundstücksverweisung des § 578 Abs. 1 eröffnet keine entsprechende Anwendung des § 552 Abs. 1." plotRemoval (some (compensationFor plotRemoval)),
  exclusionDemo "AUSSCHLUSS-OHNE-AUSGLEICH" "Eine wirksame Abrede zum Wegnahmerecht würde einen angemessenen Ausgleich voraussetzen. Die wohnraummietvertragliche Bestimmung schließt die Wegnahme aus und sieht ausdrücklich keinen angemessenen Ausgleich vor." removal .no,
  exclusionDemo "AUSSCHLUSS-MIT-AUSGLEICH" "Die wohnraummietvertragliche Ausschlussvereinbarung sieht einen für dieses Wegnahmerecht angemessenen Ausgleich vor. Der Anspruch auf den vereinbarten Ausgleich und sonstige Klauselgrenzen bleiben eigenständige Fragen." removal .yes,
  exclusionDemo "AUSSCHLUSS-AUSGLEICH-OFFEN" "Der wohnraummietvertragliche Ausschluss ist vereinbart. Es ist offen, ob die Vereinbarung dafür einen rechtlich angemessenen Ausgleich vorsieht." removal .unknown,
  exclusionDemo "AUSSCHLUSS-GEWERBERAUM" "Der Ausschluss betrifft eine Gewerbewerkstatt. Die Regel über den vertraglichen Ausschluss gilt im direkten Wohnraumfall. § 578 Abs. 2 Satz 1 verweist auf die Zahlungsabwendung nach Absatz 1." commercial .no,
  sublettingDemo "TEIL-NACH-VERTRAG" "Luan will Kian das Zimmer zum Innenhof mit Flurmitbenutzung überlassen. Das berechtigte Interesse entsteht am Zeitpunkt 16 nach dem Vertragsschluss 10. Die drei belegten Bewertungen schließen Hindernisse aus." sublet,
  sublettingDemo "TEIL-VOR-MIETBEGINN" "Am Zeitpunkt 18 begehrt Luan die Erlaubnis für die künftige vertragsgemäße Teilnutzung. Vertragsschluss und spätere Interessenentstehung sind bereits belegt. Der vereinbarte Mietbeginn liegt bei 20." beforeTerm,
  sublettingDemo "INTERESSE-VORABSCHLUSS" "Das rechtlich erhebliche Interesse an diesem Zimmer besteht schon am Zeitpunkt 9. Der Mietvertrag wird erst zum Zeitpunkt 10 geschlossen." previouslyKnown,
  sublettingDemo "WOHNUNG-INSGESAMT" "Der bezeichnete Nutzungsumfang ist rechtlich als Überlassung der ganzen Wohnung eingeordnet." { sublet with extent := .whole .yes },
  sublettingDemo "ZEITREIHENFOLGE-OFFEN" "Vertragsschluss und Entstehung des Interesses haben dieselbe gespeicherte Zeitmarke. Welche Tatsache früher eintrat, geht aus der Akte noch nicht hervor." (sameTick .unknown),
  sublettingDemo "PERSOENLICHER-GRUND" "Für genau Kian und diese Teilüberlassung ist ein wichtiger rechtlicher Grund in seiner Person festgestellt." (obstacles { ordinaryObstacles with importantReasonInThisPerson := .yes }),
  sublettingDemo "UEBERBELEGUNG" "Bei Kians Einzug würde der bezeichnete Wohnraum gerade durch diese zusätzliche Nutzung übermäßig belegt. Das ist ausdrücklich als rechtliche Beurteilungsprämisse angegeben." (obstacles { ordinaryObstacles with wouldCauseOvercrowding := .yes }),
  sublettingDemo "SONSTIGE-UNZUMUTBARKEIT" "Ein sonstiger konkret bezeichneter und rechtlich einschlägiger Grund macht die Überlassung auch bei höherer Miete unzumutbar." (obstacles { ordinaryObstacles with reasonableness := .otherwiseUnreasonable "Anderer qualifizierter Grund R17" .yes }),
  sublettingDemo "BELEGUNG-OFFEN" "Die Belegung nach der geplanten Teilüberlassung ist rechtlich noch nicht eingeordnet. Die Bewertungen zu den übrigen Zweigen liegen vor." (obstacles { ordinaryObstacles with wouldCauseOvercrowding := .unknown }),
  demo "ZUSCHLAG-OHNE-ERLAUBNIS" "Die Teilüberlassung ist bei einem rechtlich angemessenen Zuschlag von 18 EUR zumutbar. Die Erlaubnisakte hat bis zum Prüfzeitpunkt keine Erlaubnis für Kian ergeben und ist für diesen Umfang vollständig." 55
    ((onlyIf (some proposedIncrease)).findings ++ permissionRules intendedUse home withoutPermit 55),
  sublettingDemo "ZUSCHLAGSHOEHE-OFFEN" "Die Zumutbarkeit setzt einen angemessenen Zuschlag voraus. Der Betrag des Vorschlags ist noch offen." (onlyIf (some { proposedIncrease with increaseCents := .unknown })),
  sublettingDemo "ZUSCHLAG-UNANGEMESSEN" "Der bezeichnete Zuschlag von 18 EUR ist im konkret geänderten Sachverhalt ausdrücklich unangemessen. Die dem Grunde nach erforderliche angemessene Erhöhung ist davon getrennt bewertet." (onlyIf (some { proposedIncrease with adequateIncreaseMakesThisUseReasonable := .no })),
  demo "NACHTEILIGE-KLAUSEL" "Eine belegt vereinbarte Klausel schließt jede Teilüberlassung aus. Die Klausel weicht in diesem Wohnraummietverhältnis nach ausdrücklicher rechtlicher Einordnung zum Nachteil des Mieters von § 553 ab." 55
    [tenantDisadvantage.ineffectiveness home 55],
  demo "KLAUSEL-OHNE-NACHTEIL" "Die für genau dieses Mietverhältnis festgestellte Klausel ist ausdrücklich als nicht zum Nachteil des Mieters von § 553 abweichend eingeordnet." 55
    [({ tenantDisadvantage with deviatesFromSection553ToTenantsDisadvantage := .no } : SublettingDeviation).ineffectiveness home 55],
  demo "KLAUSEL-AUS-ANDEREM-VERTRAG" "Das einzige vorgelegte Klauseldokument gehört zu einem anderen Vertrag. Die Wirksamkeit einer möglichen Klausel dieses Vertrags bleibt offen." 55
    [({ tenantDisadvantage with lease := workshopKey } : SublettingDeviation).ineffectiveness home 55]
]

end Examples

def package : Package :=
  ⟨"lease-removal-and-subletting", "Wegnahmerecht und Gestattung der Teilüberlassung §§ 552–553 BGB", Examples.cases⟩

end GermanLegalLean.BGB.LeaseRemovalAndSubletting
