import GermanLegalLean.Statutes.BGB.PerformanceDeposit

namespace GermanLegalLean.BGB.SelfHelpSale

open PerformanceBreach (Occurrence Record)
open Obligations (Datum)
open PerformanceDeposit (DepositGrounds)

abbrev defaultSource := "bgb.383.1.1.sell-nondepositable-movable-on-creditor-default"
abbrev alternateGroundSource := "bgb.383.1.2.sell-on-alternate-deposit-ground-with-risk-or-cost"
abbrev officerSource := "bgb.383.2.1.authorized-officer-for-public-auction"
abbrev publicSource := "bgb.383.2.1.public-auction"
abbrev onsiteSource := "bgb.383.2.2.1.presence-only-auction"
abbrev virtualSource := "bgb.383.2.2.2.simultaneous-virtual-auction"
abbrev hybridSource := "bgb.383.2.2.3.simultaneous-hybrid-auction"
abbrev venueSource := "bgb.383.2.3.suitable-physical-venue"
abbrev noticeItemSource := "bgb.383.3.1.general-identification-in-public-announcement"
abbrev noticeTimeSource := "bgb.383.3.1.1.announce-time"
abbrev noticeVenueSource := "bgb.383.3.1.2.announce-venue-when-required"
abbrev noticeAccessSource := "bgb.383.3.1.3.announce-access-when-required"
abbrev vesselSource := "bgb.383.4.1.registered-vessels-excluded"
abbrev warningSource := "bgb.384.1.1.prior-warning-of-auction"
abbrev urgentSource := "bgb.384.1.1.perishability-and-danger-of-delay"
abbrev notifySource := "bgb.384.2.1.prompt-notice-of-actual-auction"
abbrev damagesSource := "bgb.384.2.1.damages-from-omission-of-notice"
abbrev impracticalWarningSource := "bgb.384.3.1.warning-may-be-omitted-if-impracticable"
abbrev impracticalNotifySource := "bgb.384.3.1.notice-may-be-omitted-if-impracticable"
abbrev directSaleSource := "bgb.385.1.free-sale-at-current-exchange-or-market-price"
abbrev brokerSource := "bgb.385.1.authorized-broker-or-auction-officer"
abbrev costSource := "bgb.386.1.creditor-bears-sale-costs"
abbrev withdrawalSource := "bgb.386.1.withdrawal-of-exact-deposited-proceeds-excludes-creditor-cost-rule"

private def premise (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def finding (id : String) (sources : List String) (subject outcome : String) (condition : Guard)
    (time : Option Tick := none) : Branch String := ⟨id, sources, subject, outcome, condition, if condition.established then time else none⟩

structure SaleKey where
  debt : CreditorDefault.Performance
  thing : String
  id : String
  actor : String
  when : Tick
  deriving BEq, Repr

def SaleKey.label (s : SaleKey) : String := s.id ++ " · " ++ s.thing

inductive VesselStatus where
  | registeredShip | registeredShipUnderConstruction | outside | unknown | disputed
  deriving Repr

def VesselStatus.excluded : VesselStatus → Evidence
  | .registeredShip | .registeredShipUnderConstruction => .yes
  | .outside => .no | .unknown => .unknown | .disputed => .disputed

structure Grounds where
  matter : PerformancePlaceAndTime.Case
  sale : SaleKey
  depositGrounds : DepositGrounds
  isExactlyTheOwedMovableThing : Evidence := .unknown
  unsuitableForDeposit : Evidence := .unknown
  vessel : VesselStatus := .unknown
  riskOfDeterioration : Evidence := .unknown
  disproportionateStorage : Evidence := .unknown
  deriving Repr

def Grounds.scope (g : Grounds) (source : String) : Guard := .all [g.matter.scope source,
  .check "Geprüfte Sache und Veräußerungsereignis sind genau dieser Schuld und dem Bezugspunkt zugeordnet"
    (g.sale.debt == g.matter.key && !g.sale.thing.isEmpty && !g.sale.id.isEmpty && !g.sale.actor.isEmpty &&
      g.matter.created.atTime ≤ g.sale.when && g.sale.when ≤ g.matter.asOf),
  premise source "Bei der konkret bezeichneten Sache handelt es sich um genau die geschuldete bewegliche Sache"
    g.isExactlyTheOwedMovableThing]

def Grounds.common (g : Grounds) (source : String) : Guard := .all [g.scope source,
  premise source "Die geschuldete Sache ist für eine Hinterlegung rechtlich ungeeignet" g.unsuitableForDeposit,
  .deny (premise vesselSource "Sache ist ein eingetragenes Schiff oder eingetragenes Schiffsbauwerk" g.vessel.excluded),
  .check "Hinterlegungsgrund ist genau der Verbindlichkeit zum Zeitpunkt des vorgesehenen Selbsthilfeverkaufs zugeordnet"
    (g.depositGrounds.key == g.sale.debt && g.depositGrounds.reachedAt == g.sale.when)]

def Grounds.delayAtSale (g : Grounds) : Guard := match g.depositGrounds.delay with
  | .calculated f =>
    if f.key == g.sale.debt && g.sale.when ≤ f.asOf && f.asOf ≤ g.matter.asOf then
      f.activeGuard g.sale.when
    else premise defaultSource "Eine für diese Verbindlichkeit und diesen Zeitpunkt passende Verzugsakte ist offen" .unknown
  | .assessed e => premise defaultSource "Der Gläubiger befindet sich im Zeitpunkt des Verkaufs rechtlich im Annahmeverzug" e
  | .unknown => premise defaultSource "Annahmeverzug zum Verkaufszeitpunkt ist offen" .unknown
  | .disputed => premise defaultSource "Annahmeverzug zum Verkaufszeitpunkt ist streitig" .disputed

def Grounds.throughDefault (g : Grounds) : Guard := .all [g.common defaultSource, g.delayAtSale]

def Grounds.throughAlternateGround (g : Grounds) : Guard := .all [g.common alternateGroundSource,
  .any [g.depositGrounds.personal, g.depositGrounds.identity],
  .any [premise alternateGroundSource "Der Verderb gerade dieser Sache ist zu besorgen" g.riskOfDeterioration,
    premise alternateGroundSource "Die Aufbewahrung verursacht unverhältnismäßige Kosten" g.disproportionateStorage]]

def Grounds.allowed (g : Grounds) : Guard := .any [g.throughDefault, g.throughAlternateGround]

def Grounds.rules (g : Grounds) : List (Branch String) := [
  finding "self-help-sale-in-creditor-default" [defaultSource] g.sale.label
    "Der Annahmeverzug trägt die Befugnis zur Versteigerung der konkret nicht hinterlegungsfähigen Sache und Hinterlegung des Erlöses."
    g.throughDefault,
  finding "self-help-sale-in-alternate-ground-with-deterioration-or-disproportionate-cost" [alternateGroundSource] g.sale.label
    "Ein Grund nach § 372 Satz 2 trägt wegen befürchteten Verderbs oder unverhältnismäßiger Aufbewahrungskosten den Selbsthilfeverkauf."
    g.throughAlternateGround,
  finding "registered-ship-or-shipbuilding-excluded" [vesselSource] g.sale.label
    "Für das eingetragene Schiff oder eingetragene Schiffsbauwerk finden § 383 Abs. 1 bis 3 keine Anwendung."
    (.all [g.scope vesselSource, premise vesselSource "Eingetragenes Schiff oder eingetragenes Schiffsbauwerk ist festgestellt" g.vessel.excluded])]

inductive OfficerRole where
  | appointedAuctioneer (publiclyAppointed sworn currentlyQualifiedForThisType : Evidence)
  | bailiff (district : String) (appointedAndActiveForDistrict : Evidence)
  | other | unknown | disputed
  deriving Repr

structure OfficerReview where
  sale : SaleKey
  person : String
  districtOfThingAtSale : String
  role : OfficerRole
  deriving Repr

def OfficerReview.qualified (r : OfficerReview) (sale : SaleKey) : Guard :=
  if r.sale != sale || r.person != sale.actor then
    premise officerSource "Befugnis gerade dieser Person zum angegebenen Vorgang ist offen" .unknown
  else match r.role with
  | .appointedAuctioneer appointed sworn scope => .all [
      premise officerSource "Versteigerer ist von zuständiger Stelle öffentlich bestellt" appointed,
      premise officerSource "Versteigerer ist wirksam vereidigt" sworn,
      premise officerSource "Die gegenwärtige Bestellung erstreckt sich rechtlich auf die beurteilte Art der Versteigerung"
        scope]
  | .bailiff district active => .all [
      if district.isEmpty || r.districtOfThingAtSale.isEmpty then
        premise officerSource "Gerichtsbezirk der Sache und Bestellung des Gerichtsvollziehers müssen zugeordnet sein" .unknown
      else .check "Gerichtsvollzieher ist für den Bezirk der Sache bestellt" (district == r.districtOfThingAtSale),
      premise officerSource "Gerichtsvollzieher ist für diesen Bezirk in diesem Zeitpunkt rechtlich bestellt und zuständig" active]
  | .other => .check "Die bezeichnete Person ist weder bestellter und vereidigter Versteigerer noch zuständiger Gerichtsvollzieher" false
  | .unknown => premise officerSource "Rechtlich einschlägige Versteigerer- oder Gerichtsvollzieherstellung ist offen" .unknown
  | .disputed => premise officerSource "Rechtlich einschlägige Versteigerer- oder Gerichtsvollzieherstellung ist streitig" .disputed

/-- The civil auction qualifications and the commercial authority's notice are
    independently recorded. This link does not replace the public announcement. -/
structure CommercialAuctionReview where
  sale : SaleKey
  authority : String
  applies : Evidence := .unknown
  noticeRuleLegallyMetOrExempt : Evidence := .unknown
  deriving Repr

def CommercialAuctionReview.administrativeNotice (r : CommercialAuctionReview) (sale : SaleKey) : Guard :=
  if r.sale != sale || r.authority.isEmpty then .fact "VerstV-Akte für die konkrete Versteigerung und Behörde fehlt" .unknown
  else .all [.fact "§ 3 VerstV ist für diese gewerbliche Versteigerung rechtlich einschlägig" r.applies,
    .fact "Behördenanzeige, rechtmäßige Verkürzung oder Ausnahme sind für diese Versteigerung rechtlich festgestellt"
      r.noticeRuleLegallyMetOrExempt]

inductive AuctionMode where
  | onsite (venue : String) (exclusivePhysicalParticipation venueSuitable : Evidence)
  | virtual (access : String) (liveElectronicParticipation noPhysicalAttendance : Evidence)
  | hybrid (venue access : String) (liveRemoteWithoutAttendance venueSuitable : Evidence)
  | unknown | disputed
  deriving Repr

inductive ModeKind where
  | onsite | virtual | hybrid
  deriving BEq, Repr

def AuctionMode.kind (m : AuctionMode) (expected : ModeKind) : Evidence := match m with
  | .onsite .. => if expected == .onsite then .yes else .no
  | .virtual .. => if expected == .virtual then .yes else .no
  | .hybrid .. => if expected == .hybrid then .yes else .no
  | .unknown => .unknown | .disputed => .disputed

def AuctionMode.qualified (m : AuctionMode) : Guard := match m with
  | .onsite venue physical suitable => .all [
      .check "Ausschließlicher Versteigerungsort ist konkret bezeichnet" !venue.isEmpty,
      premise onsiteSource "Teilnahme an der Versteigerung erfolgt ausschließlich an diesem Ort" physical,
      premise venueSource "Der physische Versteigerungsort ist rechtlich geeignet" suitable]
  | .virtual access live remote => .all [
      .check "Elektronischer Zugang ist konkret bezeichnet" !access.isEmpty,
      premise virtualSource "Elektronische Beteiligung erfolgt zeitgleich in der Versteigerung" live,
      premise virtualSource "Beteiligte nehmen ohne physische Präsenz am Versteigerungsort teil" remote]
  | .hybrid venue access live suitable => .all [
      .check "Versteigerungsort und elektronischer Zugang sind konkret bezeichnet" (!venue.isEmpty && !access.isEmpty),
      premise hybridSource "Am Standort laufende Versteigerung eröffnet gleichzeitig elektronische Teilnahme ohne Präsenz am Standort" live,
      premise venueSource "Der physische Versteigerungsort ist rechtlich geeignet" suitable]
  | .unknown => premise publicSource "Art der öffentlichen Versteigerung ist offen" .unknown
  | .disputed => premise publicSource "Art der öffentlichen Versteigerung ist streitig" .disputed

def AuctionMode.physicalVenue (m : AuctionMode) : Datum (Option String) := match m with
  | .onsite venue .. | .hybrid venue .. => .found (some venue)
  | .virtual .. => .found none | .unknown => .unknown | .disputed => .disputed

def AuctionMode.electronicAccess (m : AuctionMode) : Datum (Option String) := match m with
  | .virtual access .. | .hybrid _ access .. => .found (some access)
  | .onsite .. => .found none | .unknown => .unknown | .disputed => .disputed

structure Announcement where
  sale : SaleKey
  published : Occurrence
  aheadOfEventAtSameTick : Evidence := .unknown
  publicForThisAuction : Evidence := .unknown
  generallyDesignatesThing : Evidence := .unknown
  time : Datum (Option Tick) := .unknown
  venue : Datum (Option String) := .unknown
  access : Datum (Option String) := .unknown
  deriving Repr

def Announcement.base (n : Announcement) (g : Grounds) : Guard := .all [
  .check "Bekanntmachung betrifft dieselbe Sache und genau die geplante Versteigerung" (n.sale == g.sale),
  n.published.observed g.sale.when "Bekanntmachung ist bis zur Versteigerung tatsächlich erfolgt" [noticeItemSource],
  if n.published.atTime == g.sale.when then
    premise noticeItemSource "Reihenfolge der öffentlichen Bekanntmachung vor der Versteigerung ist bei gleicher Zeitangabe geklärt"
      n.aheadOfEventAtSameTick
  else .top,
  premise noticeItemSource "Für die konkrete Versteigerung besteht eine öffentliche Bekanntmachung" n.publicForThisAuction,
  premise noticeItemSource "Gegenstand ist in dieser öffentlichen Bekanntmachung allgemein bezeichnet" n.generallyDesignatesThing]

def Announcement.requiredTime (n : Announcement) (g : Grounds) : Guard :=
  n.time.checked "Öffentliche Zeitangabe für die konkrete Versteigerung ist offen" [noticeTimeSource]
    (fun time => .check "Angekündigter Termin ist der Termin der konkreten Versteigerung" (time == some g.sale.when))

private def requiredDisclosure (needed supplied : Datum (Option String)) (source label : String) : Guard :=
  needed.checked (label ++ " und einschlägige Versteigerungsart sind offen") [source] fun required =>
    match required with
    | none => .top
    | some expected => supplied.checked (label ++ " ist in der Bekanntmachung noch offen") [source]
        (fun actual => .check (label ++ " stimmt mit der konkreten Versteigerung überein") (actual == some expected && !expected.isEmpty))

def Announcement.requiredVenue (n : Announcement) (m : AuctionMode) : Guard :=
  requiredDisclosure m.physicalVenue n.venue noticeVenueSource "Bekannt gemachter Versteigerungsort"

def Announcement.requiredAccess (n : Announcement) (m : AuctionMode) : Guard :=
  requiredDisclosure m.electronicAccess n.access noticeAccessSource "Bekannt gemachte elektronische Zugangsdaten"

inductive PrivateNoticeKind where
  | warning | completedAuctionNotice
  deriving BEq, Repr

structure PrivateNotice where
  sale : SaleKey
  kind : PrivateNoticeKind
  sentBy : String
  reachedParty : String
  actuallyReached : Occurrence
  concernsThisSaleAndRecipient : Evidence := .unknown
  legallyTimelyOrderAtSharedTick : Evidence := .unknown
  withoutCulpableDelayFollowingAuction : Evidence := .unknown
  reachedRepresentativeForThisCreditor : Evidence := .unknown
  deriving Repr

def PrivateNotice.scope (n : PrivateNotice) (g : Grounds) (kind : PrivateNoticeKind) (source : String) : Guard := .all [
  .check "Mitteilung stammt aus derselben Schuldbeziehung und betrifft genau diese Versteigerung"
    (n.sale == g.sale && n.kind == kind && n.sentBy == g.sale.debt.debtor && !n.reachedParty.isEmpty),
  n.actuallyReached.observed g.matter.asOf "Die Mitteilung ist dem maßgeblichen Gläubiger zugegangen" [source],
  .any [.check "Die Mitteilung erreichte den bezeichneten Gläubiger" (n.reachedParty == g.sale.debt.creditor),
    premise source "Der Empfänger ist für den bezeichneten Gläubiger hinsichtlich dieser Mitteilung rechtlich empfangsbefugt"
      n.reachedRepresentativeForThisCreditor],
  premise source "Erklärung ist für diesen Vorgang und diesen Gläubiger rechtlich einschlägig"
    n.concernsThisSaleAndRecipient]

structure PreWarning where
  delivered : Record PrivateNotice := {}
  goodsSubjectToPerishing : Evidence := .unknown
  dangerFromDeferringTheAuction : Evidence := .unknown
  impracticableForThisCreditor : Evidence := .unknown
  deriving Repr

def PreWarning.warned (f : PreWarning) (g : Grounds) : Guard :=
  f.delivered.guard "Versteigerung wurde dem Gläubiger vorab wirksam angedroht" [warningSource] fun n => .all [
    n.scope g .warning warningSource,
    if n.actuallyReached.atTime == g.sale.when then
      premise warningSource "Bei gleicher Zeitmarke ist der frühere Zugang der Androhung rechtlich festgestellt"
        n.legallyTimelyOrderAtSharedTick
    else .check "Rechtlich erheblicher Zugang der Androhung liegt vor dem Versteigerungstermin"
      (n.actuallyReached.atTime < g.sale.when)]

def PreWarning.urgent (f : PreWarning) : Guard := .all [
  premise urgentSource "Die Sache ist dem Verderb ausgesetzt" f.goodsSubjectToPerishing,
  premise urgentSource "Gerade mit dem Aufschub der Versteigerung ist Gefahr verbunden" f.dangerFromDeferringTheAuction]

def PreWarning.impracticable (f : PreWarning) : Guard :=
  premise impracticalWarningSource "Androhung ist im Verhältnis zu diesem Gläubiger und diesem Vorgang untunlich" f.impracticableForThisCreditor

def PreWarning.satisfied (f : PreWarning) (g : Grounds) : Guard :=
  .any [f.warned g, f.urgent, f.impracticable]

def PreWarning.rules (f : PreWarning) (g : Grounds) : List (Branch String) := [
  finding "prior-warning-or-recognized-exception" [warningSource] g.sale.label
    "Die Androhung vor dem Termin oder eine bezeugte gesetzliche Ausnahme trägt diese Voraussetzung der Versteigerung."
    (.all [g.allowed, f.satisfied g]),
  finding "joint-perishability-and-danger-permit-no-warning" [urgentSource] g.sale.label
    "Wegen drohenden Verderbs und der konkret belegten Gefahr des Aufschubs darf die Androhung unterbleiben."
    (.all [g.allowed, f.urgent]),
  finding "impracticable-prior-warning-may-be-omitted" [impracticalWarningSource] g.sale.label
    "Die konkret untunliche Androhung darf unterbleiben."
    (.all [g.allowed, f.impracticable])]

inductive SaleKind where
  | publicAuction | freeHand
  deriving BEq, Repr

structure ActualSale where
  sale : SaleKey
  kind : SaleKind
  completed : Occurrence
  saleEffectivelyCarriedOut : Evidence := .unknown
  priceCent : Option Nat := none
  currency : String
  deriving Repr

def ActualSale.effective (a : ActualSale) (g : Grounds) (kind : SaleKind) (source : String) : Guard := .all [
  .check "Tatsächlicher Verkauf betrifft dieselbe Sache, denselben Vorgang und die richtige Verkaufsart"
    (a.sale == g.sale && a.kind == kind && a.completed.atTime == g.sale.when),
  a.completed.observed g.matter.asOf "Die Veräußerung ist tatsächlich durchgeführt" [source],
  premise source "Rechtlich beurteilte erfolgreiche tatsächliche Veräußerung erfolgte in diesem Umfang"
    a.saleEffectivelyCarriedOut]

structure NoticeBreach where
  sale : SaleKey
  firstMissed : Occurrence
  legallyMissedAtThisTime : Evidence := .unknown
  afterAuctionAtSharedTick : Evidence := .unknown
  deriving Repr

def NoticeBreach.qualifies (b : NoticeBreach) (g : Grounds) : Guard :=
  if b.sale != g.sale then premise damagesSource "Rechtlich erheblicher Eintritt des Versäumnisses zu dieser Auktion ist offen" .unknown
  else .all [
    b.firstMissed.observed g.matter.asOf "Rechtlicher Eintritt des Benachrichtigungsversäumnisses" [damagesSource],
    if b.firstMissed.atTime == g.sale.when then
      premise damagesSource "Bei gleicher Zeitmarke trat das Versäumnis nach der Versteigerung ein"
        b.afterAuctionAtSharedTick
    else .check "Rechtlich belegtes Benachrichtigungsversäumnis folgt der Versteigerung" (g.sale.when < b.firstMissed.atTime),
    premise damagesSource "Für die konkret geschuldete Benachrichtigung war die Grenze der Unverzüglichkeit verstrichen"
      b.legallyMissedAtThisTime]

structure PostNotification where
  delivered : Record PrivateNotice := {}
  impracticableForThisCreditor : Evidence := .unknown
  lossCausedByFailure : Evidence := .unknown
  identifiedBreach : Option NoticeBreach := none
  deriving Repr

def PostNotification.impracticable (f : PostNotification) : Guard :=
  premise impracticalNotifySource "Die nachträgliche Benachrichtigung ist im konkreten Fall untunlich" f.impracticableForThisCreditor

def PostNotification.deliveryAfterAuction (n : PrivateNotice) (g : Grounds) : Guard := .all [
    n.scope g .completedAuctionNotice notifySource,
    if n.actuallyReached.atTime == g.sale.when then
      premise notifySource "Bei gleicher Zeitmarke ist der Zugang nach der tatsächlichen Versteigerung belegt"
        n.legallyTimelyOrderAtSharedTick
    else .check "Benachrichtigung folgt auf die tatsächliche Versteigerung" (g.sale.when < n.actuallyReached.atTime)]

def PostNotification.sentInTime (f : PostNotification) (g : Grounds) : Guard :=
  f.delivered.guard "Rechtlich unverzügliche Benachrichtigung von der tatsächlichen Versteigerung" [notifySource] fun n => .all [
    deliveryAfterAuction n g,
    premise notifySource "Benachrichtigung über tatsächliche Versteigerung ist rechtlich unverzüglich erfolgt"
      n.withoutCulpableDelayFollowingAuction]

def PostNotification.failedInTime (f : PostNotification) (g : Grounds) : Guard :=
  let timely := f.sentInTime g
  let adjudged := match f.identifiedBreach with
    | some b => b.qualifies g
    | none => premise damagesSource "Ob die rechtlich zulässige Zeit für die Benachrichtigung verstrichen ist, bleibt offen" .unknown
  let late := match f.delivered.selected with
    | some n => .all [.deny timely, deliveryAfterAuction n g, .deny (premise notifySource
        "Die bezeugte tatsächliche Benachrichtigung ist unverzüglich erfolgt" n.withoutCulpableDelayFollowingAuction)]
    | none => .bottom
  if timely.established && adjudged.established then
    premise damagesSource "Die Belege für eine rechtzeitige Benachrichtigung und das Versäumnis derselben Pflicht widersprechen einander" .disputed
  else if timely.established then .deny timely
  else .any [adjudged, late]

def PostNotification.rules (f : PostNotification) (g : Grounds) (actualAuction : Guard) : List (Branch String) :=
  let duty := Guard.all [g.scope notifySource, actualAuction, .deny f.impracticable]
  [finding "debtor-must-promptly-inform-creditor-after-actual-auction" [notifySource] g.sale.label
      "Nach tatsächlicher Versteigerung ist der Gläubiger unverzüglich zu benachrichtigen."
      duty (some g.sale.when),
   finding "damages-only-for-causally-harmful-omission-of-notice" [damagesSource] g.sale.label
      "Die pflichtwidrig unterbliebene unverzügliche Benachrichtigung begründet Ersatz für den konkret verursachten Schaden."
      (.all [duty, f.failedInTime g, premise damagesSource "Gerade die unterlassene rechtzeitige Benachrichtigung verursacht den bezeichneten Schaden"
        f.lossCausedByFailure]),
   finding "impracticable-post-auction-notice-may-be-omitted" [impracticalNotifySource] g.sale.label
      "Wegen bezeugter Untunlichkeit darf die Benachrichtigung von dieser tatsächlichen Versteigerung unterbleiben."
      (.all [g.scope impracticalNotifySource, actualAuction, f.impracticable])]

structure PublicAuction where
  grounds : Grounds
  officer : OfficerReview
  mode : AuctionMode := .unknown
  actuallyOpenToPublic : Evidence := .unknown
  announcement : Record Announcement := {}
  warning : PreWarning := {}
  notification : PostNotification := {}
  realised : Record ActualSale := {}
  commercialReview : Option CommercialAuctionReview := none
  deriving Repr

def PublicAuction.publicParticipation (f : PublicAuction) : Guard := .all [
  premise publicSource "Die beurteilte konkrete Versteigerung erfolgt öffentlich" f.actuallyOpenToPublic,
  f.mode.qualified]

def PublicAuction.announcementCovers (f : PublicAuction) : Guard :=
  f.announcement.guard "Öffentliche Bekanntmachung erfüllt die zum Modus gehörenden Angaben" [noticeItemSource] fun n => .all [
    n.base f.grounds, n.requiredTime f.grounds, n.requiredVenue f.mode, n.requiredAccess f.mode]

def PublicAuction.allowed (f : PublicAuction) : Guard := .all [
  f.grounds.allowed, f.officer.qualified f.grounds.sale, f.publicParticipation, f.announcementCovers,
  f.warning.satisfied f.grounds]

def PublicAuction.actual (f : PublicAuction) : Guard :=
  f.realised.guard "Tatsächlich verwirklichte öffentliche Versteigerung" [publicSource]
    (fun a => a.effective f.grounds .publicAuction publicSource)

def PublicAuction.qualifiedSale (f : PublicAuction) : Guard := .all [f.allowed, f.actual]

def PublicAuction.rules (f : PublicAuction) : List (Branch String) :=
  let sale := f.grounds.sale
  let select (kind : ModeKind) (id source message : String) :=
    finding id [source] sale.label message (.all [f.grounds.scope source, f.publicParticipation,
      premise source "Beurteilte Art der konkreten Versteigerung" (f.mode.kind kind)])
  let announcements := f.announcement.selected.toList.flatMap fun n =>
    [finding "item-generally-described-in-public-announcement" [noticeItemSource] sale.label
        "Die öffentliche Bekanntmachung bezeichnet die zu versteigernde Sache allgemein." (n.base f.grounds),
     finding "auction-time-publicly-announced" [noticeTimeSource] sale.label
        "Der Zeitpunkt wurde für die konkret bezeichnete Versteigerung öffentlich bekannt gemacht."
        (.all [n.base f.grounds, n.requiredTime f.grounds]),
     finding "required-venue-is-publicly-announced" [noticeVenueSource] sale.label
        "Der bei dieser Präsenz- oder Hybridauktion erforderliche physische Ort wurde öffentlich bekannt gemacht."
        (.all [n.base f.grounds, f.mode.physicalVenue.checked "Einschlägiger physischer Ort" [noticeVenueSource]
            (fun v => .check "Versteigerungsort ist erforderlich" v.isSome), n.requiredVenue f.mode]),
     finding "required-electronic-access-is-publicly-announced" [noticeAccessSource] sale.label
        "Die bei dieser virtuellen oder hybriden Auktion erforderlichen Zugangsdaten wurden öffentlich bekannt gemacht."
        (.all [n.base f.grounds, f.mode.electronicAccess.checked "Einschlägiger elektronischer Zugang" [noticeAccessSource]
            (fun v => .check "Elektronischer Zugang ist erforderlich" v.isSome), n.requiredAccess f.mode])]
  let trade := f.commercialReview.toList.map fun r =>
    finding "administrative-notice-under-ordinance-on-auctions-separately-reviewed" [] sale.label
      "Die gesonderte Anzeige gegenüber der zuständigen Behörde nach § 3 VerstV oder einschlägige Ausnahme ist bezeugt."
      (r.administrativeNotice sale)
  f.grounds.rules ++ [
    finding "qualified-public-auction-officer" [officerSource] sale.label
      "Berechtigter öffentlich bestellter und vereidigter Versteigerer oder für die Sache örtlich bestellter Gerichtsvollzieher ist belegt."
      (.all [f.grounds.scope officerSource, f.officer.qualified sale]),
    finding "public-participation-of-this-auction" [publicSource] sale.label
      "Öffentlichkeit und die rechtlich gewählte Form der konkreten Versteigerung sind belegt."
      (.all [f.grounds.scope publicSource, f.publicParticipation]),
    select .onsite "qualified-on-site-public-auction" onsiteSource "Die Versteigerung erfolgt ausschließlich an dem bezeichneten Ort.",
    select .virtual "qualified-common-time-virtual-public-auction" virtualSource
      "Die virtuelle Versteigerung findet bei gleichzeitiger elektronischer Beteiligung ohne physische Präsenz der Beteiligten am Versteigerungsort statt.",
    select .hybrid "qualified-common-time-hybrid-public-auction" hybridSource
      "Die Versteigerung am bezeichneten Ort ermöglicht gleichzeitige elektronische Beteiligung ohne physische Präsenz der online Beteiligten.",
    finding "physical-venue-suits-selected-auction" [venueSource] sale.label
      "Der für die gewählte Präsenz- oder Hybridauktion rechtlich erforderliche Versteigerungsort ist geeignet."
      (.all [f.grounds.scope venueSource, f.mode.physicalVenue.checked "Einschlägiger physischer Ort" [venueSource]
          (fun v => .check "Bei dieser Auktion ist ein physischer Ort erforderlich" v.isSome), f.mode.qualified]),
    finding "public-auction-permitted-in-this-scope" [publicSource, defaultSource, alternateGroundSource, warningSource] sale.label
      "Die konkret geplante öffentliche Versteigerung erfüllt die geprüften BGB-Voraussetzungen."
      f.allowed (some sale.when),
    finding "public-self-help-auction-was-actually-completed" [publicSource, defaultSource, alternateGroundSource] sale.label
      "Die in diesem Fall zulässige öffentliche Versteigerung ist in der erfassten Rechtsbeziehung tatsächlich durchgeführt."
      f.qualifiedSale (some sale.when)] ++ announcements ++ f.warning.rules f.grounds ++
    f.notification.rules f.grounds (.all [f.grounds.allowed, f.actual]) ++ trade

inductive FreeHandAuthority where
  | commercialBroker (sale : SaleKey) (person : String)
      (isCommercialBroker publiclyAuthorizedForThisSale : Evidence)
  | auctionOfficer (review : OfficerReview)
  | unknown | disputed
  deriving Repr

def FreeHandAuthority.qualified (a : FreeHandAuthority) (sale : SaleKey) : Guard := match a with
  | .commercialBroker key person broker authorized =>
    if key != sale || person != sale.actor then
      premise brokerSource "Rechtliche Ermächtigung dieses Handelsmaklers für genau diesen Vorgang ist offen" .unknown
    else .all [premise brokerSource "Handelsmaklerstellung der konkret beauftragten Person ist festgestellt" broker,
      premise brokerSource "Die Person ist zu einem solchen freihändigen Verkauf öffentlich ermächtigt" authorized]
  | .auctionOfficer review => review.qualified sale
  | .unknown => premise brokerSource "Die Befugnis der Verkaufsperson für den freihändigen Verkauf ist offen" .unknown
  | .disputed => premise brokerSource "Die Befugnis der Verkaufsperson für den freihändigen Verkauf ist streitig" .disputed

inductive PriceOrigin where
  | exchange | market | neither | unknown | disputed
  deriving Repr

def PriceOrigin.qualifies : PriceOrigin → Evidence
  | .exchange | .market => .yes | .neither => .no | .unknown => .unknown | .disputed => .disputed

structure CurrentPrice where
  sale : SaleKey
  origin : PriceOrigin
  amountCent : Option Nat := none
  currency : String
  currentForThisThingAtSale : Evidence := .unknown
  deriving Repr

def CurrentPrice.known (p : CurrentPrice) (sale : SaleKey) : Guard :=
  if p.sale != sale then premise directSaleSource "Laufender Börsen- oder Marktpreis für die richtige Sache ist offen" .unknown
  else .all [
    premise directSaleSource "Die bezeichnete Sache hat einen Börsen- oder Marktpreis" p.origin.qualifies,
    premise directSaleSource "Der belegte Preis ist der laufende Preis für diese Sache zum tatsächlichen Verkaufszeitpunkt"
      p.currentForThisThingAtSale,
    if p.amountCent.isSome && !p.currency.isEmpty then .top else
      premise directSaleSource "Betrag und Währung des laufenden Preises müssen festgestellt sein" .unknown]

def CurrentPrice.paidExactly (p : CurrentPrice) (g : Grounds) (a : ActualSale) : Guard :=
  .all [p.known g.sale, match p.amountCent, a.priceCent with
    | some expected, some price =>
      if a.currency.isEmpty then premise directSaleSource "Währung des Veräußerungspreises fehlt" .unknown
      else .check "Der Verkauf erfolgte genau zum laufenden Börsen- oder Marktpreis"
        (expected == price && p.currency == a.currency)
    | _, _ => premise directSaleSource "Tatsächlicher und laufender Preis sind noch nicht vollständig beziffert" .unknown]

structure FreeSale where
  grounds : Grounds
  authority : FreeHandAuthority := .unknown
  price : CurrentPrice
  noticesInSelectedLegalTreatment : Evidence := .unknown
  realised : Record ActualSale := {}
  deriving Repr

def FreeSale.allowed (f : FreeSale) : Guard := .all [
  f.grounds.allowed, f.authority.qualified f.grounds.sale, f.price.known f.grounds.sale,
  premise directSaleSource "Eine auf diesen Freihandverkauf gegebenenfalls entsprechend anzuwendende Androhungsanforderung ist rechtlich geklärt und erfüllt oder entbehrlich"
    f.noticesInSelectedLegalTreatment]

def FreeSale.actual (f : FreeSale) : Guard :=
  f.realised.guard "Tatsächlich verwirklichter freihändiger Verkauf zum laufenden Preis" [directSaleSource] fun a => .all [
    a.effective f.grounds .freeHand directSaleSource, f.price.paidExactly f.grounds a]

def FreeSale.qualifiedSale (f : FreeSale) : Guard := .all [f.allowed, f.actual]

def FreeSale.rules (f : FreeSale) : List (Branch String) :=
  let sale := f.grounds.sale
  f.grounds.rules ++ [
    finding "freehand-sale-actor-has-legal-authority" [brokerSource] sale.label
      "Der beauftragte Handelsmakler ist öffentlich ermächtigt oder die beauftragte Person ist zur öffentlichen Versteigerung befugt."
      (.all [f.grounds.scope brokerSource, f.authority.qualified sale]),
    finding "freehand-sale-permitted-at-current-exchange-or-market-price" [directSaleSource, brokerSource] sale.label
      "Die Voraussetzungen eines freihändigen Verkaufs durch die konkret befugte Person zum laufenden Börsen- oder Marktpreis sind belegt."
      f.allowed (some sale.when),
    finding "permitted-freehand-sale-actually-completed-at-running-price" [directSaleSource, brokerSource] sale.label
      "Der im Fall zulässige freihändige Verkauf ist tatsächlich zum laufenden Preis bewirkt."
      f.qualifiedSale (some sale.when)]

inductive Realisation where
  | auction (auction : PublicAuction)
  | directSale (sale : FreeSale)
  deriving Repr

def Realisation.grounds : Realisation → Grounds
  | .auction f => f.grounds | .directSale f => f.grounds

def Realisation.realised : Realisation → Record ActualSale
  | .auction f => f.realised | .directSale f => f.realised

def Realisation.qualifiedSale : Realisation → Guard
  | .auction f => f.qualifiedSale | .directSale f => f.qualifiedSale

def Realisation.rules : Realisation → List (Branch String)
  | .auction f => f.rules | .directSale f => f.rules

private def order (source label : String) (earlier later : Tick) (atSharedTime : Evidence) : Guard :=
  if earlier == later then premise source (label ++ " und Reihenfolge bei gleicher Zeitmarke") atSharedTime
  else .check label (earlier < later)

structure ProceedsDeposit where
  sale : SaleKey
  id : String
  office : String
  entry : Occurrence
  amountCent : Option Nat := none
  currency : String
  exactProceedsOfThisSale : Evidence := .unknown
  legallyDesignatedOffice : Evidence := .unknown
  relatesToThisCreditorPosition : Evidence := .unknown
  happensAfterSaleAtSharedTick : Evidence := .unknown
  deriving Repr

def ProceedsDeposit.qualifies (p : ProceedsDeposit) (r : Realisation) : Guard :=
  let g := r.grounds
  .all [r.qualifiedSale,
    .check "Die bezeichnete Erlöshinterlegung gehört zu dieser Veräußerung" (p.sale == g.sale && !p.id.isEmpty && !p.office.isEmpty),
    p.entry.observed g.matter.asOf "Tatsächliche Einlegung bei der Hinterlegungsstelle" [defaultSource, alternateGroundSource],
    order defaultSource "Die tatsächliche Erlöshinterlegung folgt dem Verkauf" g.sale.when p.entry.atTime
      p.happensAfterSaleAtSharedTick,
    premise defaultSource "Die konkrete Stelle ist rechtlich zur Aufnahme zuständig" p.legallyDesignatedOffice,
    premise defaultSource "Die Erlöshinterlegung ist dem Gläubiger aus diesem Schuldverhältnis zugeordnet" p.relatesToThisCreditorPosition,
    premise defaultSource "Die bezeichneten Mittel stammen aus genau dieser Veräußerung und sind der hinterlegbare Erlös"
      p.exactProceedsOfThisSale,
    match r.realised.selected with
    | none => premise defaultSource "Der konkrete Verkauf und seine Erlösgröße sind offen" .unknown
    | some a => match p.amountCent, a.priceCent with
      | some amount, some price =>
        if p.currency.isEmpty || a.currency.isEmpty then premise defaultSource "Währung des bezifferten Erlöses ist offen" .unknown
        else .check "Der hinterlegte Erlös stimmt in Betrag und Währung mit der konkreten Veräußerung überein"
          (amount == price && p.currency == a.currency)
      | _, _ => premise defaultSource "Höhe des erzielten und des tatsächlich hinterlegten Erlöses ist offen" .unknown]

structure ProceedsWithdrawal where
  sale : SaleKey
  depositId : String
  office : String
  debtor : String
  returned : Occurrence
  amountCent : Option Nat := none
  currency : String
  legallyReturnedToDebtor : Evidence := .unknown
  happensAfterDepositAtSharedTick : Evidence := .unknown
  deriving Repr

def ProceedsWithdrawal.qualifies (w : ProceedsWithdrawal) (r : Realisation) (p : ProceedsDeposit) : Guard :=
  let g := r.grounds
  .all [
    .check "Tatsächliche Rücknahme betrifft diese Erlöshinterlegung, Hinterlegungsstelle und Schuldnerperson"
      (w.sale == g.sale && w.depositId == p.id && w.office == p.office && w.debtor == g.sale.debt.debtor),
    w.returned.observed g.matter.asOf "Der Erlös ist dem Schuldner tatsächlich wieder ausgekehrt" [withdrawalSource],
    order withdrawalSource "Tatsächliche Rücknahme liegt nach der Erlöshinterlegung" p.entry.atTime w.returned.atTime
      w.happensAfterDepositAtSharedTick,
    premise withdrawalSource "Der bezeichnete Vollzug ist rechtlich die wirkliche Schuldnerrücknahme des Erlöses"
      w.legallyReturnedToDebtor,
    match p.amountCent, w.amountCent with
    | some deposited, some returned =>
      if p.currency.isEmpty || w.currency.isEmpty then premise withdrawalSource "Währung des zurückgenommenen Erlöses ist offen" .unknown
      else if p.currency != w.currency then .check "Die Rücknahme betrifft eine andere Währung" false
      else if deposited == returned then .top
      else premise withdrawalSource "Die Rechtsfolgen eines vom hinterlegten Gesamterlös abweichenden Rücknahmebetrags bedürfen gesonderter Beurteilung" .unknown
    | _, _ => premise withdrawalSource "Gegenständlicher Umfang der Rücknahme ist offen" .unknown]

structure SaleCosts where
  sale : SaleKey
  kind : SaleKind
  actualCostsOfThisSale : Evidence := .unknown
  deriving Repr

def SaleCosts.allocatedScope (c : SaleCosts) (r : Realisation) : Guard :=
  let kind := match r with | .auction _ => SaleKind.publicAuction | .directSale _ => .freeHand
  .all [r.qualifiedSale,
    .check "Die Kosten betreffen genau die durchgeführte Veräußerung und ihren gewählten gesetzlichen Weg"
      (c.sale == r.grounds.sale && c.kind == kind),
    premise costSource "Die bezeichneten Kosten sind rechtlich Kosten dieser durchgeführten Veräußerung"
      c.actualCostsOfThisSale]

structure Settlement where
  realisation : Realisation
  deposited : Record ProceedsDeposit := {}
  takenBack : Record ProceedsWithdrawal := {}
  costs : SaleCosts
  deriving Repr

def Settlement.proceedsDeposited (f : Settlement) : Guard :=
  f.deposited.guard "Der aus der konkret durchgeführten Veräußerung erzielte Erlös ist rechtmäßig hinterlegt"
    [defaultSource, alternateGroundSource] (fun p => p.qualifies f.realisation)

def Settlement.proceedsTakenBack (f : Settlement) : Guard :=
  f.takenBack.guard "Der Schuldner hat genau den hinterlegten Erlös tatsächlich zurückgenommen" [withdrawalSource] fun w =>
    .all [f.proceedsDeposited, match f.deposited.selected with
      | some p => w.qualifies f.realisation p
      | none => premise withdrawalSource "Eine konkrete Erlöshinterlegung für die beurteilte Rücknahme muss feststehen" .unknown]

def Settlement.creditorBearsCosts (f : Settlement) : Guard :=
  .all [f.costs.allocatedScope f.realisation, .deny f.proceedsTakenBack]

def Settlement.withdrawalExcludesCreditorCosts (f : Settlement) : Guard :=
  .all [f.costs.allocatedScope f.realisation, f.proceedsTakenBack]

def Settlement.rules (f : Settlement) : List (Branch String) :=
  let g := f.realisation.grounds
  f.realisation.rules ++ [
    finding "proceeds-of-identical-sale-actually-deposited" [defaultSource, alternateGroundSource] g.sale.label
      "Der Erlös aus der konkret zulässigen und tatsächlich bewirkten Veräußerung ist bei der zugeordneten Stelle hinterlegt."
      f.proceedsDeposited (f.deposited.selected.map (fun p => p.entry.atTime)),
    finding "creditor-bears-costs-of-actual-auction-or-freehand-sale" [costSource] g.sale.label
      "Den Gläubiger treffen die Kosten dieser Versteigerung oder dieses freihändigen Verkaufs."
      f.creditorBearsCosts,
    finding "withdrawal-of-identical-deposited-proceeds-excludes-creditor-cost-rule" [withdrawalSource] g.sale.label
      "Die tatsächliche Rücknahme genau des hinterlegten Erlöses durch den Schuldner sperrt die Kostenzuweisung nach § 386."
      f.withdrawalExcludesCreditorCosts (f.takenBack.selected.map (fun w => w.returned.atTime))]

namespace Examples

private def dated (name : String) (t : Tick) : Occurrence := ⟨name, t, .yes⟩
private def recorded (a : α) : Record α := ⟨some a, .yes⟩
private def absent : Record α := ⟨none, .yes⟩
private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def branch (id : String) (rules : List (Branch String)) : Guard :=
  ((rules.find? (fun b => b.id == id)).map (fun b => b.guard)).getD .bottom

private def debt : CreditorDefault.Performance :=
  ⟨"Forderung F", "Transportgut", "V", "Dora", "Erik"⟩

private def matter : PerformancePlaceAndTime.Case :=
  ⟨debt, dated "Entstehung des Leistungsanspruchs" 5, 70, .yes, .yes⟩

private def key : SaleKey := ⟨debt, "Kiste Feigen", "Verkauf V1", "Agnes", 40⟩

private def grounds : Grounds :=
  ⟨matter, key, ⟨40, debt, .assessed .yes, .no, .no, .no, .no, .no⟩,
    .yes, .yes, .outside, .no, .no⟩

private def alternate : Grounds :=
  { grounds with
    depositGrounds := { grounds.depositGrounds with
      delay := .assessed .no
      otherCreditorPersonalObstacle := .yes
      cannotPerformSafelyDueToThisObstacle := .yes }
    disproportionateStorage := .yes }

private def unknownIdentity : Grounds :=
  { alternate with
    depositGrounds := { alternate.depositGrounds with
      otherCreditorPersonalObstacle := .no
      cannotPerformSafelyDueToThisObstacle := .no
      creditorIdentityUncertain := .yes
      uncertaintyIsNonnegligent := .yes
      cannotPerformSafelyDueToUncertainty := .yes }
    riskOfDeterioration := .yes
    disproportionateStorage := .no }

private def appointed : OfficerReview := ⟨key, "Agnes", "Nord", .appointedAuctioneer .yes .yes .yes⟩
private def bailiff : OfficerReview := { appointed with role := .bailiff "Nord" .yes }

private def announcement : Announcement :=
  ⟨key, dated "Allgemeine öffentliche Versteigerungsbekanntmachung" 20, .unknown, .yes, .yes,
    .found (some 40), .found (some "Halle"), .found none⟩

private def warnAct : PrivateNotice :=
  ⟨key, .warning, "Dora", "Erik", dated "Versteigerung angedroht" 27, .yes, .unknown, .unknown, .no⟩

private def warned : PreWarning := ⟨recorded warnAct, .no, .no, .no⟩
private def noWarning : PreWarning := { warned with delivered := absent }
private def urgent : PreWarning := { noWarning with goodsSubjectToPerishing := .yes, dangerFromDeferringTheAuction := .yes }
private def noticeAct : PrivateNotice :=
  { warnAct with
    kind := .completedAuctionNotice
    actuallyReached := dated "Nachricht an Gläubiger zugegangen" 42
    withoutCulpableDelayFollowingAuction := .yes }

private def actualAuction : ActualSale :=
  ⟨key, .publicAuction, dated "Tatsächliche Versteigerung" 40, .yes, some 8000, "EUR"⟩

private def base : PublicAuction :=
  ⟨grounds, appointed, .onsite "Halle" .yes .yes, .yes, recorded announcement, warned,
   ⟨recorded noticeAct, .no, .yes, none⟩, recorded actualAuction, none⟩

private def virtual : PublicAuction :=
  { base with
    mode := .virtual "V1-Zugang" .yes .yes
    announcement := recorded { announcement with venue := .found none, access := .found (some "V1-Zugang") } }

private def hybrid : PublicAuction :=
  { base with
    mode := .hybrid "Halle" "V1-Zugang" .yes .yes
    announcement := recorded { announcement with access := .found (some "V1-Zugang") } }

private def missedNotice : PublicAuction :=
  { base with notification := { base.notification with
    delivered := absent
    identifiedBreach := some ⟨key, dated "Eintritt des rechtlichen Versäumnisses" 45, .yes, .unknown⟩ } }

private def freeAct : ActualSale := { actualAuction with
  kind := .freeHand
  completed := dated "Tatsächlicher freihändiger Verkauf" 40 }

private def free : FreeSale :=
  ⟨grounds, .commercialBroker key "Agnes" .yes .yes, ⟨key, .exchange, some 8000, "EUR", .yes⟩, .yes, recorded freeAct⟩

private def deposit : ProceedsDeposit :=
  ⟨key, "E1", "Hinterlegungsstelle Nord", dated "Erfolgreiche Erlöshinterlegung" 50, some 8000, "EUR", .yes, .yes, .yes, .unknown⟩

private def takeBack : ProceedsWithdrawal :=
  ⟨key, "E1", "Hinterlegungsstelle Nord", "Dora", dated "Erlös zurückgegeben" 55, some 8000, "EUR", .yes, .unknown⟩

private def balance : Settlement := ⟨.auction base, recorded deposit, absent, ⟨key, .publicAuction, .yes⟩⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem twoCreditorGroundsShareOnlyTheNondepositableMovableThreshold :
  grounds.throughDefault.established ∧ grounds.throughAlternateGround.established false ∧
  alternate.throughDefault.established false ∧ alternate.throughAlternateGround.established ∧
  unknownIdentity.throughAlternateGround.established ∧
  ({ alternate with disproportionateStorage := .no }).allowed.established false ∧
  unresolved ({ alternate with disproportionateStorage := .unknown }).allowed ∧
  ({ alternate with unsuitableForDeposit := .no }).allowed.established false ∧
  ({ grounds with vessel := .registeredShipUnderConstruction }).allowed.established false ∧
  (branch "registered-ship-or-shipbuilding-excluded" ({ grounds with vessel := .registeredShip }).rules).established := by decide

theorem authorityDependsOnAppointmentAndOathOrOnTheDistrictOfTheThing :
  (appointed.qualified key).established ∧
  (({ appointed with role := .appointedAuctioneer .yes .no .yes }).qualified key).established false ∧
  (({ appointed with role := .appointedAuctioneer .yes .yes .no }).qualified key).established false ∧
  (bailiff.qualified key).established ∧
  (({ bailiff with districtOfThingAtSale := "Süd" }).qualified key).established false ∧
  unresolved (({ appointed with person := "Boris" }).qualified key) := by decide

theorem changedModeRequiresMatchingPublicNoticeAndItsOwnAttendeeConditions :
  base.allowed.established ∧ virtual.allowed.established ∧ hybrid.allowed.established ∧
  ({ base with mode := hybrid.mode }).allowed.established false ∧
  ({ hybrid with mode := .hybrid "Halle" "V1-Zugang" .yes .no }).allowed.established false ∧
  ({ virtual with mode := .virtual "V1-Zugang" .no .yes }).allowed.established false ∧
  ({ virtual with actuallyOpenToPublic := .no }).allowed.established false ∧
  unresolved ({ virtual with
    announcement := recorded { announcement with venue := .found none, access := .unknown }
  }).allowed ∧
  ({ hybrid with announcement := recorded { announcement with
    access := .found (some "V1-Zugang"), published := dated "Zu spät" 41 }
  }).allowed.established false := by decide

theorem commercialAdministrativeNoticeCannotReplacePublicAnnouncement :
  let trade := CommercialAuctionReview.mk key "Gewerbeamt" .yes .yes
  let f := { base with commercialReview := some trade, announcement := absent }
  (trade.administrativeNotice key).established ∧ f.allowed.established false ∧
  (branch "administrative-notice-under-ordinance-on-auctions-separately-reviewed" f.rules).established := by decide

theorem urgentWarningExceptionNeedsBothElementsAndImpracticabilityIsIndependent :
  (warned.warned grounds).established ∧
  ({ base with warning := { noWarning with goodsSubjectToPerishing := .yes } }).allowed.established false ∧
  ({ base with warning := urgent }).allowed.established ∧
  ({ base with warning := { noWarning with impracticableForThisCreditor := .yes } }).allowed.established ∧
  ({ base with warning := { warned with
    delivered := recorded { warnAct with actuallyReached := dated "Erst danach angedroht" 41 }
  }}).allowed.established false ∧
  ({ base with warning := { warned with delivered := recorded { warnAct with reachedParty := "Paul" } } }).allowed.established false := by decide

theorem subsequentNoticeAndDamageDependOnActualAuctionAndCausation :
  (branch "debtor-must-promptly-inform-creditor-after-actual-auction" base.rules).established ∧
  (branch "damages-only-for-causally-harmful-omission-of-notice" base.rules).established false ∧
  (branch "damages-only-for-causally-harmful-omission-of-notice" missedNotice.rules).established ∧
  (branch "damages-only-for-causally-harmful-omission-of-notice"
    ({ missedNotice with notification := { missedNotice.notification with delivered := {} } }).rules).established ∧
  unresolved (branch "damages-only-for-causally-harmful-omission-of-notice"
    ({ missedNotice with notification := { missedNotice.notification with delivered := recorded noticeAct } }).rules) ∧
  unresolved (branch "damages-only-for-causally-harmful-omission-of-notice"
    ({ missedNotice with notification := { missedNotice.notification with identifiedBreach := none } }).rules) ∧
  (branch "damages-only-for-causally-harmful-omission-of-notice" ({ missedNotice with
    grounds := { grounds with matter := { matter with asOf := 41 } }
  }).rules).established false ∧
  (branch "damages-only-for-causally-harmful-omission-of-notice"
    ({ missedNotice with notification := { missedNotice.notification with lossCausedByFailure := .no } }).rules).established false ∧
  (branch "debtor-must-promptly-inform-creditor-after-actual-auction" ({ missedNotice with realised := absent }).rules).established false ∧
  (branch "debtor-must-promptly-inform-creditor-after-actual-auction"
    ({ missedNotice with warning := noWarning }).rules).established ∧
  (branch "impracticable-post-auction-notice-may-be-omitted"
    ({ missedNotice with notification := { missedNotice.notification with impracticableForThisCreditor := .yes } }).rules).established := by decide

theorem lawfulActualFreeSaleNeedsTheRightActorAndExactRunningPrice :
  free.qualifiedSale.established ∧
  ({ free with authority := .auctionOfficer appointed, price := { free.price with origin := .market } }).qualifiedSale.established ∧
  ({ free with authority := .commercialBroker key "Agnes" .yes .no }).allowed.established false ∧
  ({ free with realised := recorded { freeAct with priceCent := some 7900 } }).qualifiedSale.established false ∧
  ({ free with realised := absent }).qualifiedSale.established false ∧
  unresolved ({ free with noticesInSelectedLegalTreatment := .unknown }).qualifiedSale ∧
  unresolved ({ free with realised := recorded { freeAct with priceCent := none } }).qualifiedSale := by decide

theorem onlyProperlyAssignedActualProceedsCanBeDepositedAndWithdrawn :
  balance.proceedsDeposited.established ∧
  ({ balance with deposited := recorded { deposit with entry := dated "Früher" 39 } }).proceedsDeposited.established false ∧
  ({ balance with deposited := recorded { deposit with currency := "GBP" } }).proceedsDeposited.established false ∧
  unresolved ({ balance with deposited := recorded { deposit with entry := dated "Dieselbe Uhrzeit" 40 } }).proceedsDeposited ∧
  ({ balance with takenBack := recorded takeBack }).withdrawalExcludesCreditorCosts.established ∧
  ({ balance with takenBack := recorded { takeBack with depositId := "E2" } }).withdrawalExcludesCreditorCosts.established false ∧
  ({ balance with takenBack := recorded { takeBack with returned := dated "Zu früh" 49 } }).withdrawalExcludesCreditorCosts.established false ∧
  unresolved ({ balance with takenBack := recorded { takeBack with amountCent := some 1800 } }).creditorBearsCosts := by decide

theorem creditorCostRequiresAnActualQualifiedSaleAndKnownWithdrawalStatus :
  balance.creditorBearsCosts.established ∧
  ({ balance with deposited := absent }).creditorBearsCosts.established ∧
  ({ balance with takenBack := recorded { takeBack with returned := ⟨"Nur beantragt", 55, .no⟩ } }).creditorBearsCosts.established ∧
  ({ balance with takenBack := recorded takeBack }).creditorBearsCosts.established false ∧
  unresolved ({ balance with takenBack := {} }).creditorBearsCosts ∧
  ({ balance with realisation := .auction { base with realised := absent } }).creditorBearsCosts.established false ∧
  ({ balance with realisation := .directSale free, costs := { balance.costs with kind := .freeHand } }).creditorBearsCosts.established := by decide

private def demo (id description : String) (g : Grounds) (rules : List (Branch String)) : PackageCase :=
  ⟨"shs-" ++ id, description, rules, some g.matter.asOf, [], []⟩

private def auctionDemo (id description : String) (f : PublicAuction) : PackageCase :=
  demo id description f.grounds f.rules

private def freeDemo (id description : String) (f : FreeSale) : PackageCase :=
  demo id description f.grounds f.rules

private def settledDemo (id description : String) (f : Settlement) : PackageCase :=
  demo id description f.realisation.grounds f.rules

private def auctionCases : List PackageCase := [
  auctionDemo "on-site" "Der Gläubiger ist bei t40 in Annahmeverzug. T20 erscheinen Gegenstandsbezeichnung, Termin und geeigneter Ort. Die Androhung geht dem Gläubiger t27 zu und die Benachrichtigung t42." base,
  auctionDemo "alternate-cost" "Ein Hindernis in der Person des Gläubigers verhindert sichere Leistung. Die konkrete Aufbewahrung verursacht unverhältnismäßige Kosten." { base with grounds := alternate },
  auctionDemo "alternate-perishing" "Sichere Leistung ist wegen nicht fahrlässiger Ungewissheit über den Gläubiger unmöglich. Der Verderb dieser Sache ist zu besorgen." { base with grounds := unknownIdentity },
  auctionDemo "alternate-cost-not-excessive" "Beim persönlichen Leistungshindernis ist weder Verderb zu besorgen noch unverhältnismäßiger Aufbewahrungsaufwand belegt. Beide Merkmale sind verneint."
    { base with grounds := { alternate with disproportionateStorage := .no } },
  auctionDemo "alternate-cost-open" "Beim persönlichen Leistungshindernis bleibt der unverhältnismäßige Aufbewahrungsaufwand offen."
    { base with grounds := { alternate with disproportionateStorage := .unknown } },
  auctionDemo "registered-ship" "Die schuldbezogene bewegliche Sache ist rechtlich als eingetragenes Schiff eingeordnet." { base with grounds := { grounds with vessel := .registeredShip } },
  auctionDemo "registered-shipbuilding" "Die Sonderzuordnung zum eingetragenen Schiffsbauwerk ist festgestellt." { base with grounds := { grounds with vessel := .registeredShipUnderConstruction } },
  auctionDemo "no-oath" "Die Person ist öffentlich bestellt, die Vereidigung ist ausdrücklich verneint." { base with officer := { appointed with role := .appointedAuctioneer .yes .no .yes } },
  auctionDemo "wrong-bailiff-district" "Der Gerichtsvollzieher ist für Nord bestellt. Die Sache befindet sich bei t40 rechtlich im Bezirk Süd." { base with officer := { bailiff with districtOfThingAtSale := "Süd" } },
  auctionDemo "right-bailiff-district" "Die Sache befindet sich im Bezirk, für den die Person bei t40 als Gerichtsvollzieher bestellt ist." { base with officer := bailiff },
  auctionDemo "virtual" "Elektronische Beteiligung erfolgt zeitgleich ohne physische Präsenz der Beteiligten am Versteigerungsort. Die öffentliche Bekanntmachung benennt den passenden Zugang und t40." virtual,
  auctionDemo "hybrid" "Im geeigneten Saal findet zugleich die virtuelle Teilnahme statt, für welche die Zugangsdaten veröffentlicht wurden." hybrid,
  auctionDemo "mode-changed-without-notice" "Angekündigt waren Zeit und Ort. Der tatsächliche Wechsel zur hybriden Form erhielt keine öffentliche Bekanntmachung des elektronischen Zugangs." { base with mode := hybrid.mode },
  auctionDemo "virtual-access-open" "Ob die öffentliche Bekanntmachung den elektronischen Zugang enthielt, ist für die virtuelle Versteigerung offen."
    { virtual with announcement := recorded { announcement with venue := .found none, access := .unknown } },
  auctionDemo "hybrid-venue-unsuitable" "Die hybride Teilnahme ist zeitgleich möglich. Der physische Saal ist für die konkrete Versteigerung ungeeignet."
    { hybrid with mode := .hybrid "Halle" "V1-Zugang" .yes .no },
  auctionDemo "virtual-not-live" "Die virtuelle Beteiligung war nicht zeitgleich." { virtual with mode := .virtual "V1-Zugang" .no .yes },
  auctionDemo "private-sale" "Die konkret bewertete Onlineveranstaltung steht nachweislich keinem öffentlichen Teilnehmerkreis offen." { virtual with actuallyOpenToPublic := .no },
  auctionDemo "late-announcement" "Die sonst vollständige Bekanntmachung ist t41 dokumentiert, während die geplante Auktion t40 liegt."
    { hybrid with announcement := recorded { announcement with published := dated "Nach Termin" 41, access := .found (some "V1-Zugang") } },
  auctionDemo "admin-notice-only" "Die konkrete Behördenanzeige nach § 3 VerstV ist bezeugt. Die öffentliche Bekanntmachung nach § 383 ist nachweislich ausgeblieben."
    { base with commercialReview := some ⟨key, "Gewerbeamt", .yes, .yes⟩, announcement := absent },
  auctionDemo "perishability-alone" "Die Sache ist dem Verderb ausgesetzt. Es gibt keine Androhung und keine Gefahr des weiteren Aufschubs."
    { base with warning := { noWarning with goodsSubjectToPerishing := .yes } },
  auctionDemo "warning-urgent" "Verderb und Gefahr mit einem Aufschub sind konkret belegt. Der Schuldner hat aus diesem Grund nicht vorgewarnt." { base with warning := urgent },
  auctionDemo "prior-warning-impracticable" "Die Androhung ist für den konkreten Gläubiger untunlich. Eine nachträgliche Benachrichtigung geht gleichwohl zu."
    { base with warning := { noWarning with impracticableForThisCreditor := .yes } },
  auctionDemo "warning-too-late" "Es besteht kein Ausnahmegrund. Eine Androhung geht dem Gläubiger erst t41 zu."
    { base with warning := { warned with delivered := recorded { warnAct with actuallyReached := dated "Erst nach Auktion" 41 } } },
  auctionDemo "warning-wrong-addressee" "Die Nachricht geht vor der Auktion bei einer anderen Person ohne Empfangsbefugnis ein."
    { base with warning := { warned with delivered := recorded { warnAct with reachedParty := "Paul" } } },
  auctionDemo "omission-damages" "Die Versteigerung ist t40 tatsächlich durchgeführt. Die zumutbare Benachrichtigung bleibt nachweislich über die rechtliche Grenze t45 hinaus aus und verursacht den bezeichneten Schaden." missedNotice,
  auctionDemo "missed-duty-independently-establishes-omission" "Das konkrete Versäumnis ist zum Zeitpunkt t45 rechtlich nachgewiesen. Die Liste der einzelnen Zustellbelege bleibt unvollständig."
    { missedNotice with notification := { missedNotice.notification with delivered := {} } },
  auctionDemo "missed-duty-conflicts-with-timely-delivery" "Zur selben Benachrichtigung liegen widersprechende positive Belege für Versäumnis und unverzüglichen Zugang vor."
    { missedNotice with notification := { missedNotice.notification with delivered := recorded noticeAct } },
  auctionDemo "missing-notice-window-open" "Die Benachrichtigung fehlt in der bis zum Bewertungszeitpunkt erfassten Akte. Ob die rechtliche Grenze der Unverzüglichkeit verstrichen ist, bleibt offen."
    { missedNotice with notification := { missedNotice.notification with identifiedBreach := none } },
  auctionDemo "notice-still-timely-possible" "Bei der Bewertung t41 ist die Auktion t40 tatsächlich durchgeführt. Die rechtlich maßgebliche Grenze der Unverzüglichkeit liegt erst t45."
    { missedNotice with grounds := { grounds with matter := { matter with asOf := 41 } } },
  auctionDemo "late-notice-damages" "Die Nachricht über die tatsächliche Auktion ist erst mit rechtlich festgestellter schuldhafter Verzögerung eingegangen und hat den bezeichneten Schaden verursacht."
    { base with notification := { base.notification with
      delivered := recorded { noticeAct with actuallyReached := dated "Schuldhaft verspätet" 60, withoutCulpableDelayFollowingAuction := .no } } },
  auctionDemo "no-causal-harm" "Die geschuldete Benachrichtigung bleibt aus. Ein gerade dadurch verursachter Schaden ist ausdrücklich verneint."
    { missedNotice with notification := { missedNotice.notification with lossCausedByFailure := .no } },
  auctionDemo "later-notice-impracticable" "Die Auktion ist tatsächlich durchgeführt. Eine nachträgliche Benachrichtigung des Gläubigers ist im konkreten Fall untunlich."
    { missedNotice with notification := { missedNotice.notification with impracticableForThisCreditor := .yes } },
  auctionDemo "auction-never-occurred" "Die öffentliche Versteigerung wäre zulässig. Sie hat t40 tatsächlich nicht stattgefunden."
    { missedNotice with realised := absent }]

private def freeCases : List PackageCase := [
  freeDemo "broker-at-running-exchange-price" "Ein zu solchen Verkäufen öffentlich ermächtigter Handelsmakler bewirkt den Verkauf für exakt 80 Euro, den laufenden Börsenpreis." free,
  freeDemo "auctioneer-at-running-market-price" "Die zur öffentlichen Versteigerung befugte Person verkauft freihändig zum laufenden Marktpreis in Höhe von 80 Euro."
    { free with authority := .auctionOfficer appointed, price := { free.price with origin := .market } },
  freeDemo "broker-without-authorization" "Der Handelsmakler ist für solche Verkäufe nicht öffentlich ermächtigt."
    { free with authority := .commercialBroker key "Agnes" .yes .no },
  freeDemo "not-running-price" "Der laufende Preis beträgt 80 Euro. Der Handel ist im konkreten Fall tatsächlich für 79 Euro erfolgt."
    { free with realised := recorded { freeAct with priceCent := some 7900 } },
  freeDemo "freehand-notice-interpretation-open" "Der genaue Preis und die Person sind belegt. Die entsprechende Anwendung der Androhungsanforderung bleibt im Einzelbezug ungeklärt."
    { free with noticesInSelectedLegalTreatment := .unknown }]

private def settlementCases : List PackageCase := [
  settledDemo "deposit-and-no-return" "Nach tatsächlicher Auktion t40 sind 80 Euro aus diesem Verkauf t50 hinterlegt. Die Akte schließt eine tatsächliche Rücknahme aus." balance,
  settledDemo "sale-cost-without-deposit" "Die Versteigerung und ihre Kosten sind belegt. Es erfolgt noch keine Erlöshinterlegung. Eine Schuldnerrücknahme ist ausdrücklich ausgeschlossen." { balance with deposited := absent },
  settledDemo "wrong-deposit-currency" "Zum für 80 Euro erzielten Erlös liegt eine nominell gleich hohe Einlegung in anderer Währung vor." { balance with deposited := recorded { deposit with currency := "GBP" } },
  settledDemo "before-sale-deposit" "Ein Zahlungsereignis mit sonst zugeordnetem Betrag liegt noch vor dem Veräußerungsereignis. Es belegt keine Hinterlegung des daraus erzielten Erlöses."
    { balance with deposited := recorded { deposit with entry := dated "Einlegung t39" 39 } },
  settledDemo "late-withdrawal-valid" "Die Hinterlegungsstelle hat dem Schuldner genau diesen Erlös nach der Hinterlegung tatsächlich zurückgegeben." { balance with takenBack := recorded takeBack },
  settledDemo "application-only" "Eine Rücknahme ist beantragt. Eine tatsächliche Auskehrung der konkreten Mittel an den Schuldner ist ausdrücklich verneint."
    { balance with takenBack := recorded { takeBack with returned := ⟨"Nur beantragt", 55, .no⟩ } },
  settledDemo "return-other-deposit" "Ein Rücknahmebeleg betrifft einen anderen Hinterlegungsvorgang mit demselben Betrag und derselben Währung."
    { balance with takenBack := recorded { takeBack with depositId := "E2" } },
  settledDemo "return-record-open" "Der tatsächliche Bestand einer Rücknahmeakte für den genau hinterlegten Erlös ist unbekannt." { balance with takenBack := {} },
  settledDemo "return-some-amount" "Die Akte weist eine Auszahlung in derselben Währung aus, aber einen anderen Betrag. Der Umfang einer möglichen Teilrücknahme ist rechtlich offen."
    { balance with takenBack := recorded { takeBack with amountCent := some 1800 } },
  settledDemo "freehand-costs" "Der Verkauf zum laufenden Preis durch den befugten Handelsmakler ist bewirkt. Es liegt keine Schuldnerrücknahme des Erlöses vor."
    { balance with realisation := .directSale free, costs := { balance.costs with kind := .freeHand } }]

def cases : List PackageCase := auctionCases ++ freeCases ++ settlementCases

end Examples

def package : Package := ⟨"self-help-sale", "Selbsthilfeversteigerung und freihändiger Verkauf (§§ 383–386 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.SelfHelpSale
