import GermanLegalLean.Statutes.BGB.TestamentaryLegacyAllocation
import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.MortgageOnMultipleParcels
import GermanLegalLean.Statutes.BGB.MortgageSpecialFormsAndGroundCharge
import GermanLegalLean.Statutes.BGB.ConveyanceByAgreement

namespace GermanLegalLean.BGB.TestamentaryLegacyObjectExtent

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy Scope ScopeKey)
open MortgageEstablishmentAndScope (Money)
open AvoidanceGrounds (Moment)
open Std.Internal (Rat mkRat)

abbrev accessoryId := "bgb.2164.1.1.accessory-present-at-opening-included-in-doubt"
abbrev valueLossId := "bgb.2164.2.1.testators-claim-for-post-disposition-damage-included-in-doubt"
abbrev burdenId := "bgb.2165.1.1.no-demand-for-removing-estate-items-burdens-in-doubt"
abbrev removalId := "bgb.2165.1.2.testators-existing-removal-claim-included-in-doubt"
abbrev ownChargeId := "bgb.2165.2.1.circumstances-determine-inclusion-of-testators-land-charge"
abbrev satisfactionId := "bgb.2166.1.1.legatees-duty-to-heir-to-satisfy-creditor-within-land-value"
abbrev transferValueId := "bgb.2166.1.2.value-at-legatees-acquisition-of-title"
abbrev seniorDeductionId := "bgb.2166.1.2.deduct-encumbrances-ranking-ahead-of-the-mortgage"
abbrev thirdRecoveryId := "bgb.2166.2.1.duty-limited-by-what-heir-can-recover-from-third-party"
abbrev maximumId := "bgb.2166.3.1.maximum-mortgage-excluded"
abbrev jointLimitId := "bgb.2167.1.proportional-limit-for-mortgage-shared-with-other-estate-land"
abbrev jointValuationId := "bgb.2167.2.same-valuation-rules-for-each-parcel"

private abbrev mortgageRef := MortgageEstablishmentAndScope.mortgageSource
private abbrev jointRef := MortgageOnMultipleParcels.jointCollateralSource
private abbrev maximumRef := MortgageSpecialFormsAndGroundCharge.maximumScopeSource
private abbrev conveyanceRef := LandRegisterTransactions.agreementSource

private def fact (label : String) (e : Evidence) (refs : List String) : Guard := .fact label e refs
private def gap (label : String) (refs : List String) : Guard := fact label .unknown refs
private def complete (label : String) (e : Evidence) (refs : List String) : Guard :=
  fact label (if e == .no then .unknown else e) refs
private def conflict (label : String) (refs : List String) : Guard := fact label .disputed refs

private def branch (id subject outcome : String) (sources : List String) (g : Guard) (time : Option Tick := none) : Branch String :=
  ⟨id, sources.eraseDups, subject, outcome, g, if g.established then time else none⟩

private def linked (b : Bool) (label : String) (refs : List String) : Guard :=
  if b then .top else gap label refs

private def strictBefore (a b : Option Tick) (label : String) (refs : List String) : Guard :=
  match a, b with
  | some x, some y => if x == y then gap (label ++ ". Reihenfolge bei gleicher Marke ist offen") refs else .check label (x < y)
  | _, _ => gap label refs

private def uniqueNames (items : List String) : Bool :=
  items.all (!·.isEmpty) && items.eraseDups.length == items.length

inductive ObjectKind where
  | land | movableThing | rightsPosition
  | animal (correspondingApplicationOfSelectedThingRule : Evidence)
  | unknown | disputed
  deriving Repr

structure Item where
  legacy : Legacy
  kind : ObjectKind := .unknown
  classified : Evidence := .unknown
  partOfEstateAtOpening : Evidence := .unknown
  deriving Repr

def Item.s (i : Item) : Scope := i.legacy.scope
def Item.id (i : Item) : String := i.s.benefit

def Item.thing (i : Item) (refs : List String) : Guard := .all [i.legacy.guard refs,
  fact "Rechtsnatur des konkret vermachten Gegenstands ist festgestellt" i.classified refs,
  match i.kind with
  | .land | .movableThing => .top
  | .rightsPosition => .bottom
  | .animal corresponding => fact "Die bezeichnete Sachvorschrift ist auf das vermachte Tier entsprechend anwendbar"
      corresponding (Objects.analogousSource :: refs)
  | .unknown => gap "Der vermachte Gegenstand ist rechtlich als Sache eingeordnet" refs
  | .disputed => conflict "Die rechtliche Einordnung des Vermächtnisgegenstands als Sache ist streitig" refs]

def Item.land (i : Item) (refs : List String) : Guard := .all [i.thing refs,
  match i.kind with
  | .land => .top
  | .unknown => gap "Der Vermächtnisgegenstand ist als Grundstück bestimmt" refs
  | .disputed => conflict "Grundstückseigenschaft ist streitig" refs
  | _ => .bottom]

def Item.estateItem (i : Item) (refs : List String) : Guard := .all [i.legacy.guard refs,
  fact "Dieser vermachte Gegenstand gehört beim tatsächlichen Erbfall zur Erbschaft" i.partOfEstateAtOpening refs]

inductive Issue where
  | accessory | valueLoss | burdenRemoval | testatorRemovalClaim | testatorLandCharge
  | satisfyMortgage | thirdRecovery | groupShare
  deriving BEq, Repr

inductive Interpretation where
  | statutoryDoubt | sameOutcome | differentOutcome | unknown | disputed
  deriving Repr

structure Reading where
  scope : ScopeKey
  issue : Issue
  target : String
  checkedAt : Tick
  result : Interpretation := .unknown
  interpretationForThisClause : Evidence := .unknown
  deriving Repr

def Reading.bound (r : Reading) (s : Scope) (issue : Issue) (target : String) (refs : List String) : Guard :=
  if r.scope != s.key || r.issue != issue || r.target != target || r.checkedAt != s.asOf then
    gap "Auslegungsakte betrifft dieselbe Klausel, denselben Gegenstand, diese Rechtsfrage und die Bewertung" refs
  else fact "Die rechtliche Auslegung des konkret bezeichneten Ausschnitts ist mit ihren Umständen belegt"
    r.interpretationForThisClause refs

def Reading.defaultDirection (r : Reading) (s : Scope) (issue : Issue) (target : String) (refs : List String) : Guard :=
  .all [r.bound s issue target refs,
    match r.result with
    | .statutoryDoubt => fact "Ein konkreter Auslegungszweifel ist nach Prüfung der Umstände festgestellt" .yes refs
    | .sameOutcome => fact "Der konkret ausgelegte Erblasserwille ergibt dieselbe Rechtsfolge" .yes refs
    | .differentOutcome => fact "Der konkret ausgelegte Erblasserwille weicht von der gesetzlichen Zweifelsregel ab" .no refs
    | .unknown => gap "Erblasserwille und ein etwa verbleibender rechtlicher Zweifel sind festgestellt" refs
    | .disputed => conflict "Der Erblasserwille für diesen Ausschnitt ist streitig" refs]

def Reading.circumstances (r : Reading) (s : Scope) (target : String) (refs : List String) : Guard :=
  .all [r.bound s .testatorLandCharge target refs,
    match r.result with
    | .sameOutcome => fact "Aus den Umständen ergibt sich, dass gerade das bezeichnete Recht mitvermacht ist" .yes refs
    | .differentOutcome => fact "Aus den Umständen ergibt sich, dass dieses Recht nicht mitvermacht ist" .no refs
    | .statutoryDoubt | .unknown => gap "Umstände der Zuwendung entscheiden über die Mitvermächtnisfrage an diesem Recht" refs
    | .disputed => conflict "Auslegung über Einbeziehung des testatoreigenen Rechts ist streitig" refs]

namespace ScopeEffects

structure Accessory where
  item : Item
  candidate : String
  sourceScope : ScopeKey
  accessory : Objects.AccessoryFacts
  presentAtOpening : Evidence := .unknown
  reading : Reading
  deriving Repr

def Accessory.included (f : Accessory) : Guard :=
  let refs := [accessoryId, Objects.accessorySource]
  .all [f.item.thing refs,
    linked (f.sourceScope == f.item.s.key && f.accessory.main == f.item.id && f.accessory.item == f.candidate &&
        f.accessory.atTime == f.item.s.key.fall)
      "Zubehörakte betrifft genau diese Hauptsache und das bezeichnete Zubehörstück beim Erbfall" refs,
    fact "Das Zubehörstück ist beim tatsächlichen Erbfall vorhanden" f.presentAtOpening refs,
    f.accessory.accessory, f.reading.defaultDirection f.item.s .accessory f.candidate refs]

def Accessory.rule (f : Accessory) : Branch String :=
  branch "2164-accessory-within-legacy" f.candidate
    s!"Das beim Erbfall vorhandene Zubehörstück {f.candidate} ist vom geprüften Vermächtnis umfasst."
    [accessoryId, Objects.accessorySource, Objects.marketSource] f.included

structure Damage where
  link : ScopeKey
  event : String
  damagedThing : String
  occurred : Observed := {}
  actualDamageToIdentifiedThing : Evidence := .unknown
  deriving Repr

structure ValueLossClaim where
  link : ScopeKey
  claim : String
  damage : String
  holder : String
  sameDamageCausedThisLossInValue : Evidence := .unknown
  rightToCompensationExistsForTestatorAtOpening : Evidence := .unknown
  deriving Repr

structure Compensation where
  item : Item
  damage : Damage
  claim : ValueLossClaim
  actualArrangementInThisInstrumentAtItsExecution : Evidence := .unknown
  reading : Reading
  deriving Repr

def Compensation.included (f : Compensation) : Guard :=
  let refs := [valueLossId]
  let s := f.item.s
  .all [f.item.thing refs,
    linked (f.damage.link == s.key && f.damage.damagedThing == f.item.id && f.claim.link == s.key &&
        f.claim.damage == f.damage.event && f.claim.holder == s.key.testator)
      "Beschädigung und Wertminderungsanspruch betreffen genau die vermachte Sache und den Erblasser dieser Verfügung" refs,
    .check "Beschädigungsereignis und Wertminderungsanspruch sind benannt" (!f.damage.event.isEmpty && !f.claim.claim.isEmpty),
    fact "Gerade dieses Vermächtnis wurde bei der belegten Errichtung dieser Verfügung angeordnet"
      f.actualArrangementInThisInstrumentAtItsExecution refs,
    f.damage.occurred.byTime "Tatsächliche Beschädigung der Sache" s.key.fall refs,
    strictBefore s.gift.will.executed.time f.damage.occurred.time "Anordnung liegt vor der Beschädigung" refs,
    strictBefore f.damage.occurred.time (some s.key.fall) "Beschädigung ereignete sich zu Lebzeiten des Erblassers" refs,
    fact "Das Ereignis hat die bezeichnete vermachte Sache tatsächlich beschädigt" f.damage.actualDamageToIdentifiedThing refs,
    fact "Gerade aus dieser Beschädigung ergibt sich der Anspruch auf Ersatz der Minderung des Sachwerts"
      f.claim.sameDamageCausedThisLossInValue refs,
    fact "Dem Erblasser stand dieser Wertminderungsanspruch beim Erbfall rechtlich zu"
      f.claim.rightToCompensationExistsForTestatorAtOpening refs,
    f.reading.defaultDirection s .valueLoss f.claim.claim refs]

def Compensation.rule (f : Compensation) : Branch String :=
  branch "2164-value-loss-claim-within-legacy" f.claim.claim
    s!"Der Anspruch {f.claim.claim} auf Ersatz der durch die konkrete Beschädigung verursachten Wertminderung ist mitvermacht."
    [valueLossId] f.included

structure Encumbrance where
  link : ScopeKey
  right : String
  holder : String
  asBurdenAtOpening : Evidence := .unknown
  deriving Repr

def Encumbrance.qualified (b : Encumbrance) (i : Item) (refs : List String) : Guard := .all [
  linked (b.link == i.s.key) "Belastung betrifft den vermachten Gegenstand genau dieses Erbfalls" refs,
  .check "Belastendes Recht und Rechtsinhaber sind bestimmt" (!b.right.isEmpty && !b.holder.isEmpty),
  fact "Das konkret bezeichnete Recht belastet genau diesen Gegenstand beim Erbfall" b.asBurdenAtOpening refs]

structure RemovalClaim where
  link : ScopeKey
  claim : String
  targetedRight : String
  holder : String
  existingClaimToEliminateThisRight : Evidence := .unknown
  deriving Repr

structure BurdenFacts where
  item : Item
  burden : Encumbrance
  releaseReading : Reading
  removal : Option RemovalClaim := none
  claimReading : Option Reading := none
  deriving Repr

def BurdenFacts.noBurdenFreePerformance (f : BurdenFacts) : Guard :=
  let refs := [burdenId]
  .all [f.item.estateItem refs, f.burden.qualified f.item refs,
    f.releaseReading.defaultDirection f.item.s .burdenRemoval f.burden.right refs]

def BurdenFacts.removalClaimIncluded (f : BurdenFacts) : Guard :=
  let refs := [removalId]
  .all [f.item.estateItem refs, f.burden.qualified f.item refs,
    match f.removal, f.claimReading with
    | some r, some choice => .all [linked (r.link == f.item.s.key && r.targetedRight == f.burden.right &&
          r.holder == f.item.s.key.testator) "Beseitigungsanspruch ist zu genau dieser Belastung und ihrem Erblasser zugeordnet" refs,
        .check "Beseitigungsanspruch und belastendes Recht sind gesondert bezeichnet" (!r.claim.isEmpty && r.claim != f.burden.right),
        fact "Beim Erbfall stand dem Erblasser ein konkreter Anspruch auf Beseitigung gerade dieses Rechts zu"
          r.existingClaimToEliminateThisRight refs,
        choice.defaultDirection f.item.s .testatorRemovalClaim r.claim refs]
    | _, _ => gap "Bestand des Beseitigungsanspruchs des Erblassers und Auslegung zu seiner Einbeziehung" refs]

def BurdenFacts.rules (f : BurdenFacts) : List (Branch String) :=
  [branch "2165-no-burden-free-performance-from-legacy-alone" f.burden.right
      s!"Das Vermächtnis gibt für sich keinen Anspruch gegen den Beschwerten auf Beseitigung von {f.burden.right}." [burdenId]
      f.noBurdenFreePerformance,
   branch "2165-testators-existing-removal-claim-included" (f.removal.map (·.claim) |>.getD f.burden.right)
      "Der beim Erblasser bestehende Anspruch auf Beseitigung dieses bestimmten belastenden Rechts ist mitvermacht." [removalId]
      f.removalClaimIncluded]

inductive ChargeKind where
  | mortgage | landCharge | annuityCharge | other | unknown | disputed
  deriving Repr

structure ProprietaryCharge where
  item : Item
  charge : Encumbrance
  kind : ChargeKind := .unknown
  ownChargeAtOpening : Evidence := .unknown
  reading : Reading
  deriving Repr

def ProprietaryCharge.scope (f : ProprietaryCharge) : Guard :=
  let refs := [ownChargeId]
  .all [f.item.land refs, f.charge.qualified f.item refs,
    .check "Inhaber des auf dem vermachten Grundstück ruhenden Rechts ist der Erblasser" (f.charge.holder == f.item.s.key.testator),
    fact "Der Erblasser hält das bezeichnete dingliche Recht beim Erbfall" f.ownChargeAtOpening refs,
    match f.kind with
    | .mortgage | .landCharge | .annuityCharge => .top
    | .other => .bottom
    | .unknown => gap "Bindende Einordnung als Hypothek, Grundschuld oder Rentenschuld" refs
    | .disputed => conflict "Art des auf dem Grundstück ruhenden testatoreigenen Rechts ist streitig" refs]

def ProprietaryCharge.included (f : ProprietaryCharge) : Guard :=
  .all [f.scope, f.reading.circumstances f.item.s f.charge.right [ownChargeId]]

def ProprietaryCharge.excluded (f : ProprietaryCharge) : Guard :=
  .all [f.scope, .deny (f.reading.circumstances f.item.s f.charge.right [ownChargeId])]

def ProprietaryCharge.rules (f : ProprietaryCharge) : List (Branch String) :=
  [branch "2165-testators-own-land-charge-included-from-circumstances" f.charge.right
      "Die konkreten Umstände ergeben, dass das testatoreigene Grundpfandrecht mitvermacht ist." [ownChargeId] f.included,
   branch "2165-testators-own-land-charge-excluded-from-circumstances" f.charge.right
      "Die konkreten Umstände ergeben, dass das testatoreigene Grundpfandrecht vom Vermächtnis ausgenommen ist." [ownChargeId] f.excluded]

end ScopeEffects

namespace MortgageSatisfaction

open MortgageEstablishmentAndScope (ActiveSecurity)
open MortgageOnMultipleParcels (WholeMortgage)
open MortgageSpecialFormsAndGroundCharge (MaximumMortgage)
open TestamentaryLegacyAllocation.Burden (RoleAt)

structure Link where
  scope : ScopeKey
  mortgage : String
  debt : String
  creditor : String
  debtor : String
  deriving BEq, Repr

inductive DebtBasis where
  | owedByTestator (legallyDetermined : Evidence)
  | testatorOwesSatisfactionTowardDebtor (legallyDetermined : Evidence)
  | other (legallyDetermined : Evidence)
  | unknown | disputed
  deriving Repr

inductive Form where
  | classifiedMaximum (legallyDetermined : Evidence)
  | classifiedOtherMortgage (legallyDetermined : Evidence)
  | verifiedMaximum (maximum : MaximumMortgage)
  | unknown | disputed
  deriving Repr

inductive TitleEvidence where
  | verifiedInOtherProceeding (titleAcquired : Evidence)
  | provenConveyance (title : ConveyanceByAgreement.TitleTransfer)
  | unknown | disputed
  deriving Repr

structure Transfer where
  link : Link
  act : String
  recipient : String
  when : Observed := {}
  fulfillmentOfThisLegacy : Evidence := .unknown
  title : TitleEvidence := .unknown
  deriving Repr

def Transfer.qualified (t : Transfer) (i : Item) (link : Link) (person : String) : Guard :=
  let refs := [transferValueId]
  .all [linked (t.link == link && t.recipient == person)
      "Eigentumserwerb betrifft dieses Grundstück, Vermächtnis und denselben Vermächtnisnehmer" refs,
    .check "Rechtlich vollzogener Übertragungsakt ist bezeichnet" !t.act.isEmpty,
    t.when.byTime "Der vollzogene Eigentumserwerb ist datiert" i.s.asOf refs,
    match t.when.time with
    | some when => .check "Eigentumserwerb für dieses Vermächtnis liegt beim oder nach dem Erbfall" (i.s.key.fall ≤ when)
    | none => gap "Zeitpunkt des Eigentumserwerbs ist erwiesen" refs,
    fact "Der belegte Eigentumserwerb erfolgte in Erfüllung gerade dieses Vermächtnisses" t.fulfillmentOfThisLegacy refs,
    match t.title with
    | .verifiedInOtherProceeding e => fact "Der Vermächtnisnehmer hat in diesem konkreten Vollzug tatsächlich Eigentum erlangt" e refs
    | .provenConveyance rule =>
      let m := rule.conveyance.matter
      let outcome := ConveyanceByAgreement.acquiredTitleRule rule
      .all [linked (m.parcel == i.id && m.other == person && m.id == t.act && m.asOf == i.s.asOf &&
          outcome.eventAt == t.when.time && t.when.time.isSome)
          "Auflassungsprüfung betrifft genau diesen Vollzug, seinen Erwerber und den rechtlich wirksamen Eigentumsbeginn"
          [transferValueId, conveyanceRef], outcome.guard]
    | .unknown => gap "Rechtlich wirksamer Eigentumserwerb durch die bezeichnete Person" refs
    | .disputed => conflict "Vollzogener Grundstückseigentumserwerb ist streitig" refs]

structure AmountKey where
  link : Link
  transfer : String
  atTime : Tick
  deriving BEq, Repr

structure Outstanding where
  key : AmountKey
  amount : Money
  claimInThisAmount : Evidence := .unknown
  deriving Repr

structure Premises where
  item : Item
  link : Link
  heir : String
  legatee : String
  chargeAtOpening : Evidence := .unknown
  exactDebtSecuredAtOpening : Evidence := .unknown
  basis : DebtBasis := .unknown
  form : Form := .unknown
  heirRole : Option RoleAt := none
  legateeRole : Option RoleAt := none
  transfer : Option Transfer := none
  reading : Reading
  deriving Repr

def Premises.encumberedEstateLand (f : Premises) : Guard :=
  let refs := [satisfactionId, mortgageRef]
  .all [f.item.land refs, f.item.estateItem refs,
    linked (f.link.scope == f.item.s.key) "Hypothekenakte betrifft den ausgewählten Legatsgegenstand und den Erbfall" refs,
    .check "Hypothek und der ihr zugeordnete Rechtsinhaber sind konkret bezeichnet"
      (!f.link.mortgage.isEmpty && !f.link.creditor.isEmpty),
    fact "Diese Hypothek belastet das vermachte Nachlassgrundstück beim Erbfall" f.chargeAtOpening refs]

def Premises.scope (f : Premises) : Guard :=
  let refs := [satisfactionId, mortgageRef]
  .all [f.encumberedEstateLand,
    .check "Die konkret gesicherte Schuld und ihr Schuldner sind bezeichnet" (!f.link.debt.isEmpty && !f.link.debtor.isEmpty),
    fact "Die bezeichnete Hypothek sichert beim Erbfall gerade die ausgewählte Schuld" f.exactDebtSecuredAtOpening refs]

def Premises.maximum (f : Premises) : Guard :=
  let refs := [maximumId, maximumRef]
  match f.form with
  | .classifiedMaximum e => complete "Die konkrete Hypothek ist als Höchstbetragshypothek nach § 1190 rechtlich bestimmt" e refs
  | .classifiedOtherMortgage e => .deny (complete "Rechtlich geprüfte andere Hypothek. Die Höchstbetragsform ist ausgeschlossen" e refs)
  | .verifiedMaximum maximum => .all [
      linked (maximum.id == f.link.mortgage && maximum.land.id == f.item.id &&
          maximum.beneficiary == f.link.creditor && maximum.asOf.tick? == some f.item.s.key.fall)
        "§ 1190-Prüfung betrifft diese Hypothek desselben Grundstücks beim Erbfall" refs,
      maximum.scope]
  | .unknown => gap "Rechtliche Einordnung als mögliche Höchstbetragshypothek nach § 1190" refs
  | .disputed => conflict "Anwendbarkeit der Höchstbetragsform ist streitig" refs

def Premises.debtBasis (f : Premises) : Guard :=
  let refs := [satisfactionId]
  let testator := f.item.s.key.testator
  match f.basis with
  | .owedByTestator e => .all [.check "Schuldner der gesicherten Forderung ist der Erblasser" (f.link.debtor == testator),
      fact "Die konkret gesicherte Schuld ist eine eigene Schuld des Erblassers" e refs]
  | .testatorOwesSatisfactionTowardDebtor e => .all [
      .check "Die gesicherte Schuld ist die Schuld eines anderen als des Erblassers" (f.link.debtor != testator),
      fact "Der Erblasser war dem bezeichneten Schuldner gegenüber zur Berichtigung genau dieser Schuld verpflichtet" e refs]
  | .other e => .deny (complete "Qualifizierter Schuldbezug zum Erblasser ist in beiden Alternativen ausgeschlossen" e refs)
  | .unknown => gap "Eigene Schuld des Erblassers oder Pflicht zur Berichtigung gegenüber dem Schuldner" refs
  | .disputed => conflict "Der für diese Schuld erforderliche Bezug zum Erblasser ist streitig" refs

def Premises.parties (f : Premises) : Guard :=
  let refs := [satisfactionId]
  let ascertain (r : Option RoleAt) (person : String) (k : TestamentaryLegacyAllocation.Burden.Role) := match r with
    | some record => record.isRole f.item.s person f.item.s.asOf k refs
    | none => gap s!"Erben- oder Vermächtnisnehmerstellung von {person} im geprüften Ausschnitt" refs
  .all [.check "Erbe und Vermächtnisnehmer sind in diesem bilateralen Pflichtverhältnis verschiedene bestimmte Personen"
      (!f.heir.isEmpty && !f.legatee.isEmpty && f.heir != f.legatee),
    ascertain f.heirRole f.heir .heir, ascertain f.legateeRole f.legatee .legatee]

def Premises.defaultBasis (f : Premises) : Guard :=
  .all [f.scope, .deny f.maximum, f.debtBasis, f.parties,
    f.reading.defaultDirection f.item.s .satisfyMortgage f.link.mortgage [satisfactionId]]

def Premises.effectiveTransfer (f : Premises) : Guard :=
  match f.transfer with
  | some t => t.qualified f.item f.link f.legatee
  | none => gap "Ein rechtlich vollzogener Eigentumserwerb dieses Vermächtnisnehmers ist nachzuweisen" [transferValueId]

def Premises.amountKey (f : Premises) : Option AmountKey := do
  let t ← f.transfer
  let atTime ← t.when.time
  pure ⟨f.link, t.act, atTime⟩

def Premises.snapshot (f : Premises) (k : AmountKey) (refs : List String) : Guard :=
  linked (f.amountKey == some k)
    "Betrags- und Wertakte ist mit diesem Grundstücksvollzug und dessen rechtlich festgestelltem Zeitpunkt verknüpft" refs

/-- `MortgageRef.asOf` bezeichnet hier den Zustand unmittelbar nach dem
    Eigentumsübergang. Die Hypothek kann bereits früher entstanden sein. -/
def Premises.securityAtTitleTransfer (f : Premises) (security : ActiveSecurity) (k : AmountKey)
    (refs : List String) : Guard :=
  let m := security.mortgage
  if f.amountKey != some k || m.id != f.link.mortgage || m.land.id != f.item.id || m.securedClaim != f.link.debt ||
      m.creditor != f.link.creditor || m.asOf.tick? != some k.atTime then
    gap "Fortbestand derselben Hypothek für dieselbe Schuld ist beim rechtlich vollzogenen Eigentumsübergang zu prüfen" refs
  else if m.owner.isEmpty then
    gap "Hypothekenakte bezeichnet den Eigentümer des vermachten Grundstücks im Zustand nach dem Vollzug" refs
  else
    let transfer := f.effectiveTransfer
    if !transfer.established then transfer
    else .all [security.guard,
      if m.owner == f.legatee then
        fact s!"Hypothekenakte und belegter Vollzug führen {f.legatee} als Eigentümer des Grundstücks bei t={k.atTime}" .yes refs
      else conflict s!"Hypothekenakte führt bei t={k.atTime} {m.owner} als Eigentümer, der belegte Eigentumserwerb zu diesem Stichtag führt {f.legatee}" refs]

inductive Priority where
  | senior | sameOrJunior | unknown | disputed
  deriving BEq, Repr

structure RankedBurden where
  valuation : AmountKey
  parcel : String
  rankedAgainst : String
  right : String
  priority : Priority := .unknown
  positionLiveAndRankAssessed : Evidence := .unknown
  deduction : Option Money := none
  deductionValueAssessed : Evidence := .unknown
  deriving Repr

structure ValueFile where
  key : AmountKey
  parcel : String
  comparedMortgage : String
  gross : Money
  valueAtPointLegallyAssessed : Evidence := .unknown
  ranking : List RankedBurden := []
  allSeniorBurdensCovered : Evidence := .unknown
  deriving Repr

def ValueFile.seniorSum (v : ValueFile) : Nat :=
  v.ranking.foldl (fun sum r =>
    if r.priority == .senior then sum + (r.deduction.map (·.units) |>.getD 0) else sum) 0

private def RankedBurden.review (r : RankedBurden) (v : ValueFile) : Guard :=
  let refs := [seniorDeductionId]
  .all [linked (r.valuation == v.key && r.parcel == v.parcel && r.rankedAgainst == v.comparedMortgage)
      "Belastung und relativer Rang gehören zu genau diesem Grundstück, derselben Hypothekenposition und der maßgeblichen Wertzeit" refs,
    .check "Die zu bewertende Belastung ist gegenüber der Hypothek gesondert identifiziert"
      (!r.right.isEmpty && r.right != r.rankedAgainst),
    fact "Bestand der Belastung im maßgeblichen Zeitpunkt und der konkrete relative Rang wurden rechtlich bestimmt"
      r.positionLiveAndRankAssessed refs,
    match r.priority with
    | .senior => .all [
        (match r.deduction with
         | some money => .check "Abzugsbetrag und Grundstückswert sind in derselben Werteinheit bestimmt"
             (!money.currencyUnit.isEmpty && money.currencyUnit == v.gross.currencyUnit)
         | none => gap "Zum voll festgestellten Vorrang ist sein rechtlich maßgeblicher Abzugsbetrag ermittelt" refs),
        fact "Wert der vorrangigen Last im selben Wertzeitpunkt ist für den Abzug festgestellt" r.deductionValueAssessed refs]
    | .sameOrJunior => .top
    | .unknown => gap "Diese Belastung geht der Hypothek im Rang vor oder steht gleich oder hinter ihr" refs
    | .disputed => conflict "Relativer Rang dieser Belastung gegenüber der Hypothek ist streitig" refs]

def ValueFile.review (v : ValueFile) (f : Premises) (debt : Outstanding) (parcel mortgage : String) : Guard :=
  let refs := [transferValueId, seniorDeductionId]
  .all [f.snapshot v.key refs,
    linked (v.parcel == parcel && v.comparedMortgage == mortgage)
      "Wertakte betrifft genau das belastete Grundstück und den Rangbezug zu seiner Hypothekenposition" refs,
    .check "Bewertung verwendet die belegte Werteinheit der gesicherten Schuld"
      (!v.gross.currencyUnit.isEmpty && v.gross.currencyUnit == debt.amount.currencyUnit),
    fact "Der Bruttowert ist für dieses Grundstück zur Zeit des bezeichneten Eigentumsübergangs rechtlich ermittelt"
      v.valueAtPointLegallyAssessed refs,
    complete "Alle beim Eigentumsübergang im Range vorgehenden Belastungen sind einzeln erfasst"
      v.allSeniorBurdensCovered refs,
    (if uniqueNames (v.ranking.map (·.right)) then .top else
      conflict "Dieselbe Belastung darf in dieser Wertakte nicht mehrfach verrechnet werden" refs),
    .all (v.ranking.map (·.review v))]

def ValueFile.net (v : ValueFile) : Nat := v.gross.units - v.seniorSum

structure RecoveryFile where
  key : AmountKey
  heir : String
  thirdParty : String
  assessedAt : Tick
  obligationTowardTestator : Evidence := .unknown
  collectibleByHeir : Option Money := none
  collectibleAmountLegallyAssessed : Evidence := .unknown
  deriving Repr

inductive ThirdRecovery where
  | noneAfterReview (key : AmountKey) (checkedAt : Tick) (noObligationTowardTestator : Evidence)
  | obligated (record : RecoveryFile)
  | unknown | disputed
  deriving Repr

def RecoveryFile.concerns (r : RecoveryFile) (f : Premises) : Guard :=
  let refs := [thirdRecoveryId]
  .all [f.snapshot r.key refs,
    linked (r.assessedAt == f.item.s.asOf && r.heir == f.heir)
      "Drittberichtigung betrifft dieselbe Schuld, denselben Erben und dessen Bewertungszeitpunkt" refs,
    .check "Die zur Berichtigung verpflichtete dritte Person ist gesondert bezeichnet"
      (!r.thirdParty.isEmpty && r.thirdParty != f.item.s.key.testator && r.thirdParty != f.heir),
    fact "Die bezeichnete dritte Person war dem Erblasser zur Berichtigung genau dieser gesicherten Schuld verpflichtet"
      r.obligationTowardTestator refs]

def ThirdRecovery.review (r : ThirdRecovery) (f : Premises) (debt : Outstanding) (reading : Option Reading) : Guard :=
  let refs := [thirdRecoveryId]
  match r with
  | .noneAfterReview k t evidence => .all [f.snapshot k refs,
      linked (t == f.item.s.asOf) "Prüfung der Drittpflicht gilt bei derselben Bewertung" refs,
      complete "Eine einschlägige Pflicht eines Dritten gegenüber dem Erblasser zur Berichtigung dieser Schuld ist ausgeschlossen"
        evidence refs]
  | .obligated record => .all [record.concerns f,
      (match reading with
       | some decision => decision.defaultDirection f.item.s .thirdRecovery record.thirdParty refs
       | none => gap "Reichweite der Zweifelsregel zur Drittberichtigung in dieser Klausel" refs),
      fact "Rechtlich festgestellt, welche Berichtigung der Erbe von diesem Dritten für dieselbe Schuld erlangen kann"
        record.collectibleAmountLegallyAssessed refs,
      match record.collectibleByHeir with
      | some amount => .check "Erlangbarer Betrag betrifft dieselbe Schuld und liegt innerhalb der belegten Summe"
          (amount.currencyUnit == debt.amount.currencyUnit && amount.units ≤ debt.amount.units)
      | none => gap "Bei diesem Dritten erlangbarer Betrag einschließlich eines gegebenenfalls festgestellten Nullbetrags" refs]
  | .unknown => gap "Pflicht eines Dritten und rechtlich erlangbare Berichtigung für diesen Erben" refs
  | .disputed => conflict "Drittpflicht oder Durchsetzbarkeit der Berichtigung ist streitig" refs

def ThirdRecovery.residual (r : ThirdRecovery) (debt : Outstanding) : Nat :=
  match r with
  | .obligated record => debt.amount.units - (record.collectibleByHeir.map (·.units) |>.getD 0)
  | _ => debt.amount.units

structure GroupValue where
  file : ValueFile
  estateParcelAtOpening : Evidence := .unknown
  deriving Repr

structure Portfolio where
  group : WholeMortgage
  memberValues : List GroupValue
  sameMortgageAcrossEstateAtOpeningAndAtValuation : Evidence := .unknown
  reading : Reading
  deriving Repr

inductive Collateral where
  | noOtherEstateParcel (key : AmountKey) (confirmed : Evidence)
  | whole (portfolio : Portfolio)
  | unknown | disputed
  deriving Repr

def Portfolio.valueOf (p : Portfolio) (parcel : String) : Option GroupValue :=
  p.memberValues.find? (·.file.parcel == parcel)

def Portfolio.totalValue (p : Portfolio) : Nat :=
  p.memberValues.foldl (fun sum entry => sum + entry.file.net) 0

def Portfolio.qualified (p : Portfolio) (f : Premises) (debt : Outstanding) : Guard :=
  let refs := [jointLimitId, jointValuationId, jointRef]
  .all [p.group.scope,
    linked (p.group.singleClaim == f.link.debt && p.group.creditor == f.link.creditor &&
        p.group.outstanding == debt.amount && p.group.asOf.tick? == some debt.key.atTime)
      "Gesamthypothek und ihre eine Schuld sind beim Eigentumsübergang für denselben Gläubiger und Betrag festgestellt" refs,
    (match p.group.parcel f.item.id with
     | some row => f.securityAtTitleTransfer row.security debt.key refs
     | none => gap "Die Hypothekenposition des vermachten Grundstücks ist in der Gesamthypothekenakte festgestellt" refs),
    complete "Sämtliche Grundstücke der Gesamthypothek sind in der Fallakte erfasst" p.group.parcelsComplete refs,
    fact "Dieselbe Gesamthypothek umfasst diese Grundstücke bereits beim Erbfall und noch bei der Wertbestimmung"
      p.sameMortgageAcrossEstateAtOpeningAndAtValuation refs,
    p.reading.defaultDirection f.item.s .groupShare p.group.id refs]

def Portfolio.review (p : Portfolio) (f : Premises) (debt : Outstanding) : Guard :=
  let refs := [jointLimitId, jointValuationId]
  let keys := p.memberValues.map (·.file.parcel)
  .all [p.qualified f debt,
    linked (uniqueNames keys && keys.length == p.group.parcelIds.length && p.group.parcelIds.all keys.contains)
      "Für jedes Grundstück der vollständigen Gesamthypothekenakte ist genau eine zugehörige Wertakte erfasst" refs,
    .all (p.memberValues.map fun entry => .all [
      complete "Diese Grundstücksposition ist beim Erbfall dem Nachlass zugeordnet. Gemischte Portfolios sind im Modell offen"
        entry.estateParcelAtOpening refs,
      (match p.group.parcel entry.file.parcel with
       | some row => entry.file.review f debt row.security.mortgage.land.id row.security.mortgage.id
       | none => gap "Die Wertakte ist der vorhandenen Gesamthypothekenposition zugeordnet" refs),
      (if entry.file.seniorSum ≤ entry.file.gross.units then .top else
         gap "Quotenberechnung mit negativem Rohwert eines Grundstücks liegt außerhalb dieses Modells" refs)]),
    (if 0 < p.totalValue then .top else gap "Für die Quote ist eine positive Summe rangbereinigter Grundstückswerte nötig" refs)]

def Portfolio.proportion (p : Portfolio) (parcel : String) : Option Rat := do
  let matching ← p.valueOf parcel
  if 0 < p.totalValue then some (mkRat (Int.ofNat matching.file.net) p.totalValue) else none

structure Facts where
  premises : Premises
  outstanding : Option Outstanding := none
  securityAtTransfer : Option ActiveSecurity := none
  individualValue : Option ValueFile := none
  thirdRecovery : ThirdRecovery := .unknown
  thirdReading : Option Reading := none
  collateral : Collateral := .unknown
  deriving Repr

def Facts.debtAtTransfer (f : Facts) (debt : Outstanding) : Guard :=
  let refs := [satisfactionId, transferValueId]
  let p := f.premises
  .all [p.snapshot debt.key refs,
    .check "Betrag der gesicherten Schuld ist in einer bezeichneten Werteinheit eingetragen" !debt.amount.currencyUnit.isEmpty,
    fact "Genau der noch betrachtete Betrag der gesicherten Forderung ist rechtlich festgestellt" debt.claimInThisAmount refs,
    match f.securityAtTransfer with
    | some security => p.securityAtTitleTransfer security debt.key refs
    | none => gap "Fortbestand der genau bezeichneten Hypothek bei der Eigentumsübertragung ist rechtlich geprüft" refs]

def Facts.thirdLimit (f : Facts) (debt : Outstanding) : Guard :=
  f.thirdRecovery.review f.premises debt f.thirdReading

def Facts.valueGuard (f : Facts) (debt : Outstanding) : Guard :=
  let p := f.premises
  match f.collateral with
  | .noOtherEstateParcel k e => .all [p.snapshot k [jointLimitId],
      complete "Kein weiteres für § 2167 relevantes Grundstück des Nachlasses trägt diese Hypothek" e [jointLimitId],
      match f.individualValue with
      | some v => v.review p debt p.item.id p.link.mortgage
      | none => gap "Einzelwert und Abzüge für dieses Grundstück sind bei Eigentumsübergang festgestellt" [transferValueId, seniorDeductionId]]
  | .whole portfolio => portfolio.review p debt
  | .unknown => gap "Weitere Nachlassgrundstücke unter derselben Hypothek und zugehörige Wertakte" [jointLimitId]
  | .disputed => conflict "Umfang der für § 2167 relevanten Grundstücksgruppe ist streitig" [jointLimitId]

def Facts.amountContext (f : Facts) (debt : Outstanding) : Guard :=
  .all [f.premises.defaultBasis, f.premises.effectiveTransfer, f.debtAtTransfer debt,
    f.thirdLimit debt, f.valueGuard debt]

structure Caps where
  debt : Nat
  coveredByLand : Nat
  afterThirdRecovery : Nat
  towardGroup : Option Rat := none
  deriving Repr, DecidableEq

/-- Für den genau ausgewiesenen Ausschnitt werden die Schranken als
    selbständige Obergrenzen auf dieselbe bezifferte Forderung angewandt. -/
def Caps.amount (c : Caps) : Rat :=
  let individual := mkRat (Int.ofNat (min c.debt (min c.coveredByLand c.afterThirdRecovery))) 1
  match c.towardGroup with
  | some limit => if limit < individual then limit else individual
  | none => individual

def Facts.caps (f : Facts) : Option Caps := do
  let debt ← f.outstanding
  if !(f.amountContext debt).established then none
  else
    let residual := f.thirdRecovery.residual debt
    match f.collateral with
    | .noOtherEstateParcel _ _ =>
      let v ← f.individualValue
      pure ⟨debt.amount.units, v.net, residual, none⟩
    | .whole portfolio =>
      let v ← portfolio.valueOf f.premises.item.id
      let fraction ← portfolio.proportion f.premises.item.id
      pure ⟨debt.amount.units, v.file.net, residual, some (mkRat (Int.ofNat debt.amount.units) 1 * fraction)⟩
    | .unknown | .disputed => none

def Facts.amount (f : Facts) : Option Rat := f.caps.map Caps.amount

theorem Facts.amount_requires_qualified_estate_debt_and_valuation (f : Facts) (caps : Caps)
    (provided : f.caps = some caps) :
    ∃ debt, f.outstanding = some debt ∧ (f.amountContext debt).established = true := by
  cases recorded : f.outstanding with
  | none => simp [Facts.caps, recorded] at provided
  | some debt =>
    refine ⟨debt, rfl, ?_⟩
    cases reviewed : (f.amountContext debt).established with
    | false => simp [Facts.caps, recorded, reviewed] at provided
    | true => rfl

def Facts.rules (f : Facts) : List (Branch String) :=
  let p := f.premises
  let time := p.transfer.bind (·.when.time)
  let subject := p.legatee ++ " · " ++ p.heir ++ " · " ++ p.item.id ++ " · " ++ p.link.debt
  let groupRefs := match f.collateral with
    | .whole _ | .unknown | .disputed => [jointLimitId, jointValuationId]
    | .noOtherEstateParcel _ _ => []
  let amountRefs := [satisfactionId, transferValueId, seniorDeductionId, thirdRecoveryId] ++ groupRefs
  let inputs := match f.outstanding with
    | some debt => f.amountContext debt
    | none => .all [p.defaultBasis, p.effectiveTransfer, gap "Betrag der genau bezeichneten gesicherten Forderung" amountRefs]
  let computed := f.amount
  let outcome := match computed, f.outstanding with
    | some a, some debt =>
      if a == 0 then "Die Obergrenze der Pflicht aus den geprüften Zweifelsregeln beträgt null."
      else s!"{p.legatee} ist {p.heir} gegenüber zur rechtzeitigen Befriedigung von {p.link.creditor} bis {a} {debt.amount.currencyUnit} verpflichtet."
    | _, _ =>
      if inputs.established false then "Die gesetzlichen Voraussetzungen für die geprüfte Bemessung der Pflicht sind im Fall widerlegt."
      else "Umfang der Pflicht zur rechtzeitigen Befriedigung des Gläubigers gegenüber dem Erben ist offen."
  [branch "2166-default-mortgage-satisfaction-basis" subject
      "Die persönliche und sachliche Grundlage der Befriedigungspflicht gegenüber dem Erben ist im geprüften Ausschnitt belegt. Der Betrag hängt von den gesetzlichen Grenzen ab."
      [satisfactionId, mortgageRef] p.defaultBasis,
   branch "2166-measure-value-at-proven-title-transfer" p.item.id
      "Für die Bewertung gilt der festgestellte Zeitpunkt, in dem der Vermächtnisnehmer Eigentum erlangte."
      [transferValueId] (.all [p.defaultBasis, p.effectiveTransfer]) time,
   branch "2166-excludes-the-verified-maximum-mortgage" p.link.mortgage
      "Die Hypothek ist eine Höchstbetragshypothek. Die Befriedigungsregeln des § 2166 greifen für diese Hypothek nicht ein."
      [maximumId, maximumRef] (.all [p.encumberedEstateLand, p.maximum]),
   branch "2166-2167-amount-of-the-duty-to-the-heir" subject outcome amountRefs
      (.all [inputs, if computed.isSome then .top else gap "Ein überprüfter Betrag ist für diese Kombination der Grenzen ermittelbar" amountRefs])] ++
  (match f.outstanding, f.thirdRecovery with
   | some debt, .obligated _ =>
     let thirdGuard := Guard.all [p.defaultBasis, p.effectiveTransfer, f.debtAtTransfer debt, f.thirdLimit debt]
     let ceiling := if thirdGuard.established then
       s!"Wegen der rechtlich erlangbaren Drittberichtigung ist die Höchstgrenze aus § 2166 Absatz 2 {f.thirdRecovery.residual debt} {debt.amount.currencyUnit}."
       else if thirdGuard.established false then "Die Voraussetzungen der Begrenzung aufgrund der geprüften Drittpflicht sind widerlegt."
       else "Die Höchstgrenze aufgrund der rechtlich erlangbaren Drittberichtigung ist noch zu bestimmen."
     [branch "2166-third-recovery-imposes-its-own-ceiling" p.link.debt
        ceiling [thirdRecoveryId] thirdGuard]
   | _, _ => []) ++
  (match f.outstanding, f.collateral with
   | some debt, .whole portfolio =>
     [branch "2167-same-valuation-date-and-senior-deductions-for-all-estate-parcels" portfolio.group.id
        "Für sämtliche erfassten Grundstücke wird der Wert mit demselben rechtlich bestimmten Eigentumszeitpunkt und Abzug der jeweils vorrangigen Lasten ermittelt."
        [jointLimitId, jointValuationId, transferValueId, seniorDeductionId, jointRef]
        (.all [p.defaultBasis, p.effectiveTransfer, f.debtAtTransfer debt, portfolio.review p debt]) time]
   | _, _ => [])

end MortgageSatisfaction

namespace Examples

open ScopeEffects MortgageSatisfaction
open TestamentaryDesignations (Evaluation Gift Will)
open MortgageEstablishmentAndScope (ActiveSecurity MortgageRef)
open TestamentaryLegacyAllocation.Burden (RoleAt)

private def day0 : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2025 1 1
private def moment (offset : Nat) : Moment := ⟨day0.addDays (Std.Time.Day.Offset.ofNat offset), 0⟩
private def tick (offset : Nat) : Tick := (moment offset).tick?.getD 0
private def beneficiary := "Samira"
private def testator := "Anke"
private def heir := "Bora"
private def land := "Grundstück Rosenweg 11"
private def creditor := "Sparkasse Grün"
private def currency := "Cent"

private def caseItem (id thing : String) (kind : ObjectKind) : Item :=
  let review : Evaluation := ⟨id, "", tick 56, .yes⟩
  let will : Will := ⟨review, "Testament T9", testator, Observed.at (tick 8)⟩
  let gift : Gift := ⟨will, "Vermächtnisklausel V11", "Nachlass Anke", tick 29, .yes, .yes, .unknown, .unknown⟩
  ⟨⟨⟨gift, thing, "Einzelgegenstand und geprüfter Rechtsausschnitt", .yes⟩, .yes⟩, kind, .yes, .yes⟩

private def readFor (i : Item) (issue : Issue) (target : String) (result : Interpretation := .statutoryDoubt) : Reading :=
  ⟨i.s.key, issue, target, i.s.asOf, result, .yes⟩

private def machine (id : String) : Accessory :=
  let i := caseItem id "Werkstattgrundstück K2" .land
  let candidate := "Stationäre Holzdrehbank M3"
  let a : Objects.AccessoryFacts := {
    item := candidate
    main := i.id
    atTime := i.s.key.fall
    movableOrCorrespondingAnimal := .yes
    partOfMainThing := .no
    marketRejectsAccessory := .no
    spatialRelationshipAdequate := .yes
    businessBuildingPermanentlyEquipped := .yes
    machinesOrToolsForOperation := .yes }
  ⟨i, candidate, i.s.key, a, .yes, readFor i .accessory candidate⟩

private def damaged (id : String) (eventAt : Tick := tick 20) : Compensation :=
  let i := caseItem id "Konzertbratsche A4" .movableThing
  let d : Damage := ⟨i.s.key, "Sturz D7", i.id, Observed.at eventAt, .yes⟩
  let r : ValueLossClaim := ⟨i.s.key, "Minderwertanspruch K13", d.event, testator, .yes, .yes⟩
  ⟨i, d, r, .yes, readFor i .valueLoss r.claim⟩

private def charged (id : String) : BurdenFacts :=
  let i := caseItem id "Grundstück Lindenweg 4" .land
  let b : Encumbrance := ⟨i.s.key, "Dienstbarkeit D19", "Rita", .yes⟩
  let r : RemovalClaim := ⟨i.s.key, "Anspruch auf Löschungsbewilligung K23", b.right, testator, .yes⟩
  ⟨i, b, readFor i .burdenRemoval b.right, some r, some (readFor i .testatorRemovalClaim r.claim)⟩

private def ownedCharge (id : String) (result : Interpretation) (kind : ChargeKind := .landCharge) : ProprietaryCharge :=
  let i := caseItem id "Grundstück Lindenweg 4" .land
  let b : Encumbrance := ⟨i.s.key, "Dingliches Recht G6", testator, .yes⟩
  ⟨i, b, kind, .yes, readFor i .testatorLandCharge b.right result⟩

private def amount (units : Nat) : Money := ⟨units, currency⟩

private def active (p : Premises) (mortgage parcel owner : String) (snapshotDay : Nat := 43) : ActiveSecurity :=
  let m : MortgageRef := ⟨mortgage, ⟨parcel, .land⟩, owner, p.link.creditor, p.link.debt, .yes, moment snapshotDay⟩
  ⟨m, .occurred (moment 11), .yes, .yes⟩

private def valuation (k : AmountKey) (parcel mortgage : String) (gross ahead : Nat) : ValueFile :=
  let senior : RankedBurden := ⟨k, parcel, mortgage, "Vorrang R12 " ++ mortgage, .senior, .yes, some (amount ahead), .yes⟩
  let junior : RankedBurden := ⟨k, parcel, mortgage, "Nachrang R13 " ++ mortgage, .sameOrJunior, .yes, some (amount 100000), .yes⟩
  ⟨k, parcel, mortgage, amount gross, .yes, [senior, junior], .yes⟩

private def individual (id : String) (form : Form := .classifiedOtherMortgage .yes) (debtor : String := testator)
    (basis : DebtBasis := .owedByTestator .yes) : Facts :=
  let i := caseItem id land .land
  let key : Link := ⟨i.s.key, "Hypothek H10", "Forderung F3", creditor, debtor⟩
  let t : Transfer := ⟨key, "Vollzug G13", beneficiary, Observed.at (tick 43), .yes, .verifiedInOtherProceeding .yes⟩
  let asHeir : RoleAt := ⟨i.s.key, heir, .heir, i.s.asOf, .yes⟩
  let asLegatee : RoleAt := ⟨i.s.key, beneficiary, .legatee, i.s.asOf, .yes⟩
  let p : Premises := ⟨i, key, heir, beneficiary, .yes, .yes, basis, form, some asHeir, some asLegatee, some t,
    readFor i .satisfyMortgage key.mortgage⟩
  let position : AmountKey := ⟨key, t.act, tick 43⟩
  ⟨p, some ⟨position, amount 80000, .yes⟩, some (active p key.mortgage i.id beneficiary),
    some (valuation position i.id key.mortgage 50000 20000), .noneAfterReview position i.s.asOf .yes, none,
    .noOtherEstateParcel position .yes⟩

private def maximumWithoutDeterminedDebt (id : String) (appliesToParcel : Bool := true) : Facts :=
  let i := caseItem id land .land
  let k : Link := ⟨i.s.key, "Hypothek H10", "", creditor, ""⟩
  let recordedParcel := if appliesToParcel then land else "Das fremde Grundstück"
  let entry : MortgageSpecialFormsAndGroundCharge.RegisteredMaximum :=
    ⟨k.mortgage, recordedParcel, "Grundbuchamt Grün", amount 80000, .occurred (moment 17), .yes⟩
  let maximum : MortgageSpecialFormsAndGroundCharge.MaximumMortgage :=
    ⟨k.mortgage, ⟨recordedParcel, .land⟩, testator, creditor, entry.registry, moment 29, entry.maximum, .yes, .yes, .yes,
      ⟨some entry, .yes⟩⟩
  ⟨{item := i, link := k, heir, legatee := beneficiary, chargeAtOpening := .yes,
    form := .verifiedMaximum maximum, reading := readFor i .satisfyMortgage k.mortgage}, none, none, none,
    .unknown, none, .unknown⟩

private def withRecovery (f : Facts) (sum : Option Nat) (available : Evidence := .yes) : Facts :=
  let p := f.premises
  let key : AmountKey := ⟨p.link, "Vollzug G13", tick 43⟩
  let r : RecoveryFile := ⟨key, heir, "Erik", p.item.s.asOf, .yes, sum.map amount, available⟩
  {f with
    thirdRecovery := .obligated r
    thirdReading := some (readFor p.item .thirdRecovery r.thirdParty)}

private def grouped (id : String) (secondEstate : Evidence := .yes) (secondChecked : Evidence := .yes)
    (ownerOfBequeathedParcel : String := beneficiary) : Facts :=
  let f := individual id
  let p := f.premises
  let second := "Grundstück Feldweg 5"
  let groupId := "Gesamthypothek GH10"
  let group : MortgageOnMultipleParcels.WholeMortgage :=
    ⟨groupId, p.link.creditor, p.link.debt, moment 43, amount 80000, .yes,
      [⟨active p p.link.mortgage land ownerOfBequeathedParcel, groupId, .yes⟩,
       ⟨active p "Hypothekenposition H11" second heir, groupId, .yes⟩], .yes⟩
  let key : AmountKey := ⟨p.link, "Vollzug G13", tick 43⟩
  let first := valuation key land p.link.mortgage 50000 20000
  let plain := valuation key second "Hypothekenposition H11" 100000 20000
  let other : ValueFile := {plain with valueAtPointLegallyAssessed := secondChecked}
  let portfolio : Portfolio := ⟨group, [⟨first, .yes⟩, ⟨other, secondEstate⟩], .yes, readFor p.item .groupShare groupId⟩
  {f with
    individualValue := none
    collateral := .whole portfolio}

private def caseReport (i : Item) (text : String) (findings : List (Branch String)) (limits : List String) : PackageCase :=
  ({i.s.gift.will.review with description := text} : Evaluation).toCase findings limits

private def accessoryCase (f : Accessory) (text : String) : PackageCase :=
  caseReport f.item text [f.rule]
    ["Geprüft ist der Umfang des Vermächtnisses. Tatsächliche Übertragung und Eigentumserwerb am Zubehör sind eigenständige Fragen."]

private def damageCase (f : Compensation) (text : String) : PackageCase :=
  caseReport f.item text [f.rule]
    ["Bestand und Gegenstand des konkreten Wertminderungsanspruchs sind Einzelfallbelege. Seine spätere Abtretung oder Erfüllung ist gesondert zu prüfen."]

private def mortgageCase (f : Facts) (text : String) : PackageCase :=
  caseReport f.premises.item text f.rules
    ["Beziffert ist die Pflicht gegenüber dem Erben aus dem betreffenden Vermächtnis. Dingliche Haftung, eigene Gläubigeransprüche, Fälligkeit im Einzelnen und tatsächliche Befriedigung sind gesonderte Fragen.",
     "Die Zahlen bezeichnen rationale Grenzwerte in derselben Werteinheit. Etwaige Rundungsregeln sind eigenständig."]

def cases : List PackageCase := [
  accessoryCase (machine "V2164-zubehoer-beim-erbfall")
    "Die Holzdrehbank dient der dauerhaft eingerichteten Werkstatt und ist beim Tod der Erblasserin weiterhin vorhandenes Zubehör. Nach Prüfung bleibt der Auslegungszweifel bestehen.",
  let f := machine "V2164-zubehoer-status-erst-nach-erbfall"
  accessoryCase {f with accessory := {f.accessory with atTime := tick 35}}
    "Die vorhandene Zubehörprüfung ist erst für den späteren Werkstattbetrieb durchgeführt. Sie erfasst den Erbfall nicht.",
  let f := machine "V2164-zubehoer-durch-willen-ausgeschlossen"
  accessoryCase {f with reading := readFor f.item .accessory f.candidate .differentOutcome}
    "Die Holzdrehbank ist beim Erbfall Zubehör. Die Auslegung ergibt, dass die Erblasserin sie aus diesem Vermächtnis ausdrücklich ausgenommen hat.",
  damageCase (damaged "V2164-minderwertanspruch-nach-anordnung")
    "Die Bratsche wird nach Anordnung des Vermächtnisses und noch zu Lebzeiten der Erblasserin beschädigt. Der zugehörige Wertminderungsanspruch steht ihr beim Erbfall zu.",
  damageCase (damaged "V2164-beschaedigung-vor-anordnung" (tick 3))
    "Der Sturz und der Wertminderungsanspruch stehen fest. Der Sturz ereignete sich schon vor der Anordnung des Vermächtnisses.",
  let f := damaged "V2164-anspruch-fuer-anderes-ereignis"
  damageCase {f with claim := {f.claim with damage := "Sturz anderer Sache"}}
    "Die zugeordnete Urkunde betrifft einen anderen Sturz. Der Anspruch aus der Beschädigung dieser Bratsche bleibt offen.",
  let f := charged "V2165-belastung-und-bestehender-beseitigungsanspruch"
  caseReport f.item
    "Die Dienstbarkeit bestand bei Anfall. Der Erblasserin stand bereits ein konkreter Anspruch auf Löschungsbewilligung für dasselbe Recht zu. Die Auslegung lässt die gesetzlichen Zweifel bestehen."
    f.rules ["Der Beseitigungsanspruch ist von einer bereits vollzogenen Löschung und von einer eigenen Pflicht des Beschwerten zur lastenfreien Leistung zu unterscheiden."],
  let f := charged "V2165-last-fremdgegenstand-bleibt-offen"
  let other := {f.burden.link with benefit := "Ein anderes Grundstück"}
  caseReport f.item "Die behauptete Dienstbarkeit betrifft ein anderes Grundstück. Der Belastungsnachweis des vermachten Grundstücks ist offen."
    ({f with burden := {f.burden with link := other}} : BurdenFacts).rules [],
  let f := ownedCharge "V2165-eigentuemerrentenschuld-umstaende-inklusion" .sameOutcome .annuityCharge
  caseReport f.item "Auf dem Grundstück ruhte eine Rentenschuld der Erblasserin. Die konkreten Umstände ergeben ihre Einbeziehung."
    f.rules ["Rechtliche Einordnung und Inhaberschaft des Rechts sind eingangs fallbezogen geprüft."],
  let f := ownedCharge "V2165-eigentuemergrundschuld-auslegung-offen" .statutoryDoubt
  caseReport f.item "Die Erblasserin war Inhaberin der am Grundstück ruhenden Grundschuld. Nach Prüfung entscheiden die bekannten Umstände ihre Mitvermächtnisfrage noch nicht."
    f.rules [],
  let f := ownedCharge "V2165-selbsteigene-hypothek-ausgenommen" .differentOutcome .mortgage
  caseReport f.item "Die rechtlich belegte eigene Hypothek der Erblasserin wird nach Auslegung der Umstände vom Grundstücksvermächtnis ausgenommen."
    f.rules [],
  mortgageCase (individual "V2166-erst-beim-eigentumserwerb-rangbereinigt")
    "Die bereits früher entstandene Hypothek des Nachlassgrundstücks sichert 80000 Cent von Ankes eigener Schuld. Beim Eigentumsübergang ist sein Wert mit 50000 Cent bestimmt. Die rechtlich bewertete vorrangige Last von 20000 Cent wird abgezogen. Eine nachrangige Last bleibt unberücksichtigt.",
  mortgageCase (individual "V2166-an-dritten-schuldner-gerichtete-berichtigungspflicht" (.classifiedOtherMortgage .yes) "Elis" (.testatorOwesSatisfactionTowardDebtor .yes))
    "Elis schuldet den gesicherten Betrag. Anke war Elis gegenüber rechtlich zur Berichtigung genau dieser Schuld verpflichtet. Die Fallakte ordnet diese Berichtigungspflicht der gesicherten Schuld zu.",
  let f := individual "V2166-hypothek-ohne-schuldbezug-zur-erblasserin" (.classifiedOtherMortgage .yes) "Elis" (.other .yes)
  mortgageCase f "Die Hypothek sichert Elis' Schuld. Anke war weder eigene Schuldnerin noch zur Berichtigung gegenüber Elis verpflichtet.",
  let f := individual "V2166-nachlasswert-statt-uebergabewert"
  let earlier := f.individualValue.map (fun v => {v with key := {v.key with atTime := tick 29}})
  mortgageCase {f with individualValue := earlier}
    "Vorhanden ist eine Wertakte zum Erbfall. Maßgeblich ist aber der spätere rechtlich belegte Eigentumsübergang.",
  let f := individual "V2166-eigentumswechsel-offen"
  mortgageCase {f with premises := {f.premises with transfer := none}}
    "Vermächtnis und Hypothek sind belegt. Ob und wann Samira dadurch Eigentum erlangt hat, bleibt offen.",
  let f := individual "V2166-widerspruechliche-eigentuemerakte-zum-vollzug"
  let p := f.premises
  mortgageCase {f with securityAtTransfer := some (active p p.link.mortgage p.item.id "Meral")}
    "Samiras Eigentumserwerb am vermachten Grundstück ist belegt. Die Hypothekenakte führt für dasselbe Grundstück zum selben Stichtag nach Vollzug Meral als Eigentümerin. Der zugehörige Pflichtumfang bleibt streitig.",
  let f := individual "V2166-fruehere-hypothekenakte-mit-altem-eigentuemer"
  let p := f.premises
  mortgageCase {f with securityAtTransfer := some (active p p.link.mortgage p.item.id heir 42)}
    "In der früheren Hypothekenakte ist der Erbe Bora Eigentümer. Der spätere Eigentumserwerb durch Samira ist belegt. Eine Hypothekenakte zum Vollzugsstichtag fehlt.",
  let f := individual "V2166-berichtigung-von-drittem-teilweise-erlangbar"
  mortgageCase (withRecovery f (some 75000))
    "Erik war Anke für diese Schuld zur Berichtigung verpflichtet. Bora kann von ihm 75000 der dokumentierten 80000 Cent erlangen. Der aus beiden Grenzen folgende Betrag beträgt 5000 Cent.",
  let f := individual "V2166-anspruch-gegen-dritten-belegt-durchsetzbarkeit-offen"
  mortgageCase (withRecovery f none .unknown)
    "Eriks Berichtigungspflicht steht fest. In welchem Umfang Bora sie für dieselbe Schuld erlangen kann, muss noch beurteilt werden.",
  let f := individual "V2166-volle-drittberichtigung"
  mortgageCase (withRecovery f (some 80000))
    "Der Erbe kann die Berichtigung der gesamten gesicherten Schuld vom Dritten erlangen. Die Obergrenze der Pflicht beträgt deshalb null.",
  mortgageCase (individual "V2166-hoechstbetragshypothek-ausgeschlossen" (.classifiedMaximum .yes))
    "Die konkret bezeichnete Hypothek des vermachten Nachlassgrundstücks ist rechtsgeprüft als Höchstbetragshypothek nach § 1190 eingeordnet.",
  mortgageCase (maximumWithoutDeterminedDebt "V2166-hoechstbetragshypothek-ohne-festgestellte-forderung")
    "Die geprüfte Registerakte enthält einen wirksam festgesetzten Haftungshöchstbetrag nach § 1190 für das konkrete Grundstück. Die gesicherte Forderung ist noch zu bestimmen.",
  mortgageCase (individual "V2166-hypothekenform-offen" .unknown)
    "Hypothekenrecht und Forderung sind bestimmt. Ob eine vom Gesetz ausgenommene Höchstbetragshypothek vorliegt, ist ungeklärt.",
  mortgageCase (grouped "V2167-rangbereinigte-verhaeltniszahl")
    "Zwei Nachlassgrundstücke sichern dieselbe Forderung über 80000 Cent. Zum Eigentumserwerb an Samiras Grundstück sind ihre rangbereinigten Werte 30000 und 80000 Cent. Der anteilige Grenzbetrag beträgt exakt 240000/11 Cent.",
  let f := grouped "V2167-grundstuecksquote-und-drittberichtigung"
  mortgageCase (withRecovery f (some 75000))
    "Die für beide rangbereinigten Grundstücke festgestellte Quote begrenzt die Pflicht. Aus der gesondert belegten Drittberichtigung folgt eine stärkere Begrenzung auf 5000 Cent.",
  mortgageCase (grouped "V2167-zweites-grundstueck-unbewertet" .yes .unknown)
    "Das zweite Grundstück ist demselben Nachlass und derselben Hypothek zugeordnet. Sein rechtlich maßgeblicher Wert ist noch nicht belegt.",
  mortgageCase (grouped "V2167-gesamthypothekenakte-widerspricht-eigentumsvollzug" .yes .yes "Meral")
    "Samiras belegter Eigentumserwerb und die Einzelakte stimmen überein. Die Gesamthypothekenakte führt für ihr Grundstück zum selben Stichtag nach Vollzug Meral als Eigentümerin.",
  mortgageCase (grouped "V2167-gemischtes-grundstuecksportfolio-offen" .no)
    "Zur selben Gesamthypothek gehört neben dem vermachten Nachlassgrundstück ein Grundstück außerhalb des Nachlasses. Die Quote für diese gemischte Konstellation bleibt offen."]

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem accessory_requires_same_main_thing_and_opening_date :
    let f := machine "Beweis Zubehör beim Erbfall"
    let later := {f with accessory := {f.accessory with atTime := tick 31}}
    let other := {f with accessory := {f.accessory with main := "Fremde Hauptsache"}}
    let excluded := {f with reading := readFor f.item .accessory f.candidate .differentOutcome}
    f.included.established = true ∧ later.included.established = false ∧
    later.included.established false = false ∧ other.included.established = false ∧
    excluded.included.established false = true := by decide

theorem value_loss_claim_requires_damage_after_arrangement_and_before_opening :
    let f := damaged "Beweis Wertminderung nach Anordnung"
    let early := damaged "Beweis früherer Schaden" (tick 3)
    let later := damaged "Beweis späterer Schaden" (tick 32)
    let tied := damaged "Beweis unklare Ordnung" (tick 8)
    let foreign := {f with claim := {f.claim with damage := "Anderes Ereignis"}}
    f.included.established = true ∧ early.included.established false = true ∧ later.included.established false = true ∧
    tied.included.established = false ∧ tied.included.established false = false ∧ foreign.included.established = false := by decide

theorem removal_claim_does_not_displace_burden_rule_and_own_charge_needs_circumstances :
    let f := charged "Beweis Belastung und Anspruch"
    let none := {f with removal := Option.none}
    let withOwn := ownedCharge "Beweis eigene Grundschuld" .sameOutcome
    let withoutOwn := ownedCharge "Beweis ausgelegte Ausnahme" .differentOutcome .annuityCharge
    let doubtful := ownedCharge "Beweis offene Umstände" .statutoryDoubt .mortgage
    f.noBurdenFreePerformance.established = true ∧ f.removalClaimIncluded.established = true ∧
    none.noBurdenFreePerformance.established = true ∧ none.removalClaimIncluded.established = false ∧
    withOwn.included.established = true ∧ withoutOwn.excluded.established = true ∧
    doubtful.included.established = false ∧ doubtful.excluded.established = false := by decide

theorem single_parcel_requires_proven_transfer_correct_valuation_and_qualified_mortgage :
    let f := individual "Beweis Auszahlungsgrenze"
    let maximum := individual "Beweis Höchstbetrag" (.classifiedMaximum .yes)
    let borrowed := individual "Beweis Prüffall fremde Schuld" (.classifiedOtherMortgage .yes) "Elis" (.testatorOwesSatisfactionTowardDebtor .yes)
    let stale := {f with individualValue := f.individualValue.map (fun (v : ValueFile) => {v with key := {v.key with atTime := tick 29}})}
    let openTransfer := {f with premises := {f.premises with transfer := none}}
    f.amount = some 30000 ∧ borrowed.amount = some 30000 ∧
    stale.amount = none ∧ openTransfer.amount = none ∧ maximum.amount = none ∧ maximum.premises.maximum.established = true := by decide

theorem security_at_valuation_distinguishes_historical_record_and_same_instant_owner_conflict :
    let f := individual "Beweis Eigentümerrolle bei Vollzug"
    let p := f.premises
    let debt : Outstanding := ⟨⟨p.link, "Vollzug G13", tick 43⟩, amount 80000, .yes⟩
    let earlier := {f with securityAtTransfer := some (active p p.link.mortgage p.item.id heir 42)}
    let conflicting := {f with securityAtTransfer := some (active p p.link.mortgage p.item.id "Meral")}
    (f.securityAtTransfer.bind fun s => s.began.when?.bind Moment.tick?) = some (tick 11) ∧
    f.amount = some 30000 ∧ conflicting.premises.effectiveTransfer.established = true ∧
    conflicting.amount = none ∧ (conflicting.debtAtTransfer debt).established false = false ∧
    (conflicting.debtAtTransfer debt).gaps.any (·.evidence == .disputed) = true ∧
    earlier.amount = none ∧ (earlier.debtAtTransfer debt).established false = false ∧
    (earlier.debtAtTransfer debt).gaps.any (·.evidence == .disputed) = false := by decide

theorem verified_maximum_excludes_satisfaction_before_the_claim_is_determined :
    let f := maximumWithoutDeterminedDebt "Beweis §1190 Höchstbetrag"
    let foreign := maximumWithoutDeterminedDebt "Beweis fremde §1190-Position" false
    f.premises.encumberedEstateLand.established = true ∧ f.premises.maximum.established = true ∧
    f.amount = none ∧ foreign.premises.maximum.established = false ∧
    foreign.premises.maximum.established false = false := by decide

theorem third_recovery_uses_only_the_amount_collectible_by_the_designated_heir :
    let f := individual "Beweis Drittberichtigung"
    let partlyCollectible := withRecovery f (some 75000)
    let total := withRecovery f (some 80000)
    let incomplete := withRecovery f none .unknown
    let wrongCurrency := match partlyCollectible.thirdRecovery with
      | .obligated r => {partlyCollectible with thirdRecovery := .obligated {r with collectibleByHeir := some ⟨75000, "Andere Einheit"⟩}}
      | _ => partlyCollectible
    partlyCollectible.amount = some 5000 ∧ total.amount = some 0 ∧ incomplete.amount = none ∧ wrongCurrency.amount = none := by decide

theorem joint_allocation_uses_all_matching_net_values_and_combines_independent_caps :
    let f := grouped "Beweis Gesamthypothek"
    let combined := withRecovery f (some 75000)
    let incomplete := grouped "Beweis lückenhafte Bewertung" .yes .unknown
    let mixed := grouped "Beweis gemischte Gruppe" .no
    (f.caps.map (·.towardGroup)) = some (some (mkRat 240000 11)) ∧
    f.amount = some (mkRat 240000 11) ∧ combined.amount = some 5000 ∧ incomplete.amount = none ∧ mixed.amount = none := by decide

theorem joint_valuation_reconciles_the_owner_of_the_bequeathed_parcel :
    let f := grouped "Beweis dieselbe Eigentümerin in beiden Akten" .yes .yes "Meral"
    let debt : Outstanding := ⟨⟨f.premises.link, "Vollzug G13", tick 43⟩, amount 80000, .yes⟩
    (f.debtAtTransfer debt).established = true ∧ f.amount = none ∧
    (f.valueGuard debt).established false = false ∧ (f.valueGuard debt).gaps.any (·.evidence == .disputed) = true := by decide

end Examples

def package : Package :=
  ⟨"testamentary-legacy-object-extent", "BGB §§ 2164–2167 · Zubehör, Belastungen und Hypothekenschuld beim Vermächtnis", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyObjectExtent
