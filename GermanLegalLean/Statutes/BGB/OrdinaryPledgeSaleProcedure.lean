import GermanLegalLean.Statutes.BGB.OrdinaryPledgeSaleAuthority
import GermanLegalLean.Statutes.BGB.SelfHelpSale

namespace GermanLegalLean.BGB.OrdinaryPledgeSaleProcedure

open AvoidanceGrounds (Moment Observation)
open MortgageEstablishmentAndScope (Money)
open PledgeIncidentsAndCare (PledgeKey)
open OrdinaryPledgeSaleAuthority (SaleAuthority firstAuthorityRule)
open SelfHelpSale (AuctionMode Announcement)

abbrev ordinarySource := "bgb.1233.1.1.ordinary-pledge-sale-procedure-under-1234-to-1240"
abbrev titleSource := "bgb.1233.2.1.enforcement-sale-with-title-against-owner"
abbrev warningSource := "bgb.1234.1.1.prior-warning-to-owner"
abbrev amountSource := "bgb.1234.1.1.warning-identifies-money-amount"
abbrev earliestWarningSource := "bgb.1234.1.2.warning-after-first-sale-authority"
abbrev omitWarningSource := "bgb.1234.1.2.warning-may-be-omitted-if-impracticable"
abbrev ordinaryMonthSource := "bgb.1234.2.1.one-month-after-warning"
abbrev alternativeMonthSource := "bgb.1234.2.2.if-warning-impracticable-one-month-after-first-authority"
abbrev publicAuctionSource := "bgb.1235.1.1.default-public-auction"
abbrev freeHandSource := "bgb.1235.2.1.free-hand-sale-at-market-or-exchange-price"
abbrev onSiteSource := "bgb.1236.1.corresponding-onsite-auction"
abbrev virtualSource := "bgb.1236.1.corresponding-virtual-auction"
abbrev hybridSource := "bgb.1236.1.corresponding-hybrid-auction"
abbrev suitableVenueSource := "bgb.1236.1.corresponding-suitable-physical-venue"
abbrev publicItemSource := "bgb.1237.1.corresponding-public-notice-thing"
abbrev publicTimeSource := "bgb.1237.1.corresponding-public-notice-time"
abbrev publicVenueSource := "bgb.1237.1.corresponding-public-notice-venue"
abbrev publicAccessSource := "bgb.1237.1.corresponding-public-notice-electronic-access"
abbrev ownerNoticeSource := "bgb.1237.2.separate-notice-to-owner"
abbrev thirdRightNoticeSource := "bgb.1237.2.separate-notice-to-third-right-holder"
abbrev impracticablePrivateNoticeSource := "bgb.1237.2.separate-notice-may-be-omitted-if-impracticable"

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

private def strictlyOrdered (x y : Observation) (orderAtTie : Evidence) (label : String) (refs : List String) : Guard :=
  match x, y with
  | .occurred a, .occurred b =>
    if same a b then premise (label ++ " bei gleichem Zeitstempel") orderAtTie refs else .check label (before a b)
  | .disputed, _ | _, .disputed => premise label .disputed refs
  | .absent, _ | _, .absent => premise label .no refs
  | _, _ => gap label refs

private def branch (id : String) (refs : List String) (subject outcome : String) (guard : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, guard, if guard.established then time else none⟩

structure ProposedSale where
  authority : SaleAuthority
  plan : String
  saleAt : Observation
  pledgor : String
  pledgorForThisSecurity : Evidence := .unknown
  statutoryOrdinaryProcedureApplies : Evidence := .unknown
  amountForWhichSaleIsProposed : Money
  legallyRelevantSaleAmount : Evidence := .unknown
  deriving Repr

def ProposedSale.key (c : ProposedSale) : PledgeKey := c.authority.security.key

def ProposedSale.asOf (c : ProposedSale) : Moment := c.authority.asOf

private def ProposedSale.identity (c : ProposedSale) (refs : List String) : Guard :=
  .all [c.authority.security.guard refs,
    .check "Der einzelne geplante Pfandverkauf ist eindeutig bezeichnet" !c.plan.isEmpty,
    ordered c.saleAt c.authority.security.atTime same "Verkaufsberechtigung und konkreter Verkauf werden zu derselben Zeit rechtlich beurteilt" refs]

private def ProposedSale.scope (c : ProposedSale) (refs : List String) : Guard :=
  .all [c.identity refs, c.authority.guard]

private def ProposedSale.ordinary (c : ProposedSale) (refs : List String) : Guard :=
  .all [c.identity refs, premise "Für dieses konkret bezeichnete Verfahren gelten die Regeln des gewöhnlichen Pfandverkaufs"
    c.statutoryOrdinaryProcedureApplies refs]

structure EnforcementTitle where
  pledge : PledgeKey
  sale : String
  title : String
  againstOwner : String
  enforceableAt : Observation
  issuedForThisSaleRight : Evidence := .unknown
  titleEnforceableAgainstLegallyRelevantOwner : Evidence := .unknown
  deriving Repr

def procedureRouteRules (c : ProposedSale) (title : Option EnforcementTitle := none) : List (Branch String) :=
  let refs := [titleSource]
  let enforcement := match title with
    | none => gap "Vollstreckbarer Titel gegen den für diese Verwertung maßgeblichen Eigentümer" refs
    | some t => .all [.check "Titel, Eigentümerstellung und genau dasselbe Verkaufsrecht sind bezeichnet"
        (t.pledge == c.key && t.sale == c.plan && !t.title.isEmpty && !t.againstOwner.isEmpty),
      ordered t.enforceableAt c.saleAt Moment.noLaterThan "Zur fraglichen Verwertung liegt der Titel vollstreckbar vor" refs,
      premise "Der titulierte Gegenstand ist das konkrete Recht dieses Pfandgläubigers zum Verkauf der Pfandsache"
        t.issuedForThisSaleRight refs,
      premise "Titel ist gegen die beim Verkauf rechtlich maßgebliche Eigentümerperson vollstreckbar"
        t.titleEnforceableAgainstLegallyRelevantOwner refs]
  [branch "1233-ordinary-procedure-follows-1234-through-1240" [ordinarySource] c.plan
    "Für den gewöhnlichen Pfandverkauf sind die Vorschriften der §§ 1234 bis 1240 maßgeblich."
    (c.ordinary [ordinarySource]) (tick c.saleAt),
   branch "1233-enforcement-procedure-available-with-title-against-owner" refs c.plan
    "Aufgrund des konkret vollstreckbaren Titels gegen den Eigentümer kann der Pfandverkauf auch nach den Vorschriften über die Veräußerung gepfändeter Sachen bewirkt werden."
    (.all [c.scope refs, enforcement]) (tick c.saleAt)]

structure FirstAuthority where
  documented : Observation
  legallyCompleteHistory : Evidence := .unknown
  deriving Repr

private def FirstAuthority.guard (a : FirstAuthority) (c : ProposedSale) (refs : List String) : Guard :=
  let f := firstAuthorityRule c.authority a.legallyCompleteHistory
  .all [f.guard,
    match f.eventAt, tick a.documented with
    | some proven, some date => .check "Kalendarisch angegebener Eintritt der Verkaufsberechtigung entspricht der belegten ersten Zeitmarke"
        (proven == date)
    | _, _ => gap "Rechtlich vollständig belegter erster Eintritt der Verkaufsberechtigung" refs]

private def earlierAuthorityForThisSale (c : ProposedSale) (already : SaleAuthority) : Guard :=
  .all [.check "Nachweis früherer Verkaufsberechtigung gehört zum selben Pfandgläubiger, Pfand und zur gesicherten Forderung"
      (already.security.key == c.key && already.claim == c.authority.claim &&
        already.security.holder == c.authority.security.holder), already.guard]

private def FirstAuthority.checkedTimeline (a : FirstAuthority) (c : ProposedSale) (independent : Option SaleAuthority)
    (refs : List String) : Guard :=
  let first := a.guard c refs
  match independent with
  | some earlier =>
    let separatelyBefore := Guard.all [earlierAuthorityForThisSale c earlier,
      ordered earlier.security.atTime a.documented before "Eigenständig belegte Verkaufsberechtigung liegt vor dem behaupteten ersten Eintritt" refs]
    if first.established && separatelyBefore.established then
      premise "Ein daneben nachgewiesener früherer Bestand widerspricht dem behaupteten ersten Eintritt derselben Verkaufsberechtigung" .disputed refs
    else first
  | none => first

structure SaleWarning where
  pledge : PledgeKey
  sale : String
  recipient : String
  sender : String
  received : Observation
  communicatedAmount : Money
  recipientWasOwnerForThisNotice : Evidence := .unknown
  effectiveByCreditorOrAuthorizedSender : Evidence := .unknown
  warnsActuallyOfThisSale : Evidence := .unknown
  followsAuthorityAtSharedMark : Evidence := .unknown
  precedesAuctionAtSharedMark : Evidence := .unknown
  deriving Repr

private def SaleWarning.target (w : SaleWarning) (c : ProposedSale) : Bool :=
  w.pledge == c.key && w.sale == c.plan && !w.recipient.isEmpty && !w.sender.isEmpty

private def SaleWarning.content (w : SaleWarning) (c : ProposedSale) : Guard :=
  let refs := [warningSource, amountSource]
  if !w.target c then gap "Verkaufsandrohung betrifft genau diese Sache und diese Verwertung" refs
  else .all [w.received.seen c.asOf "Wirksam mitgeteilte Androhung des konkreten Pfandverkaufs" refs,
    premise "Die im für Androhung rechtlich maßgeblichen Zeitpunkt zuständige Eigentümerperson erhielt die Warnung"
      w.recipientWasOwnerForThisNotice refs,
    premise "Begünstigter Pfandgläubiger oder eine rechtlich vertretungsbefugte Person drohte den Verkauf wirksam an"
      w.effectiveByCreditorOrAuthorizedSender refs,
    premise "Mitteilung ist inhaltlich die Androhung genau dieses Verkaufs" w.warnsActuallyOfThisSale refs,
    .check "Mitteilung bezeichnet den konkret in dieser Akte verlangten Geldbetrag in der richtigen Einheit"
      (w.communicatedAmount == c.amountForWhichSaleIsProposed && w.communicatedAmount.positive),
    premise "Der genannte Betrag ist rechtlich der Betrag, wegen dessen die konkrete Veräußerung erfolgen soll"
      c.legallyRelevantSaleAmount refs]

private def SaleWarning.timely (w : SaleWarning) (c : ProposedSale) (a : FirstAuthority)
    (independent : Option SaleAuthority) : Guard :=
  let refs := [warningSource, earliestWarningSource]
  let rawFirst := a.guard c refs
  let proofOfFirst := a.checkedTimeline c independent refs
  let afterFirst := strictlyOrdered a.documented w.received w.followsAuthorityAtSharedMark
    "Androhung liegt nach dem ersten Eintritt der Verkaufsberechtigung" refs
  let separateProof := match independent with
    | none => gap "Beleg bereits eingetretener Verkaufsberechtigung bei Androhung" refs
    | some already => .all [
        earlierAuthorityForThisSale c already,
        strictlyOrdered already.security.atTime w.received w.followsAuthorityAtSharedMark
          "Eine eigenständig nachgewiesene Verkaufsberechtigung bestand vor der Androhung" refs]
  let afterAuthority :=
    if rawFirst.established && afterFirst.established false && separateProof.established then
      premise "Die Nachweise widersprechen sich darin, ob die Verkaufsberechtigung schon vor dieser Androhung bestand" .disputed refs
    else if proofOfFirst.established then afterFirst
    else .any [.all [proofOfFirst, afterFirst], separateProof]
  .all [w.content c,
    if w.target c then .all [
      afterAuthority,
      strictlyOrdered w.received c.saleAt w.precedesAuctionAtSharedMark
        "Androhung geht dem konkret geprüften Verkauf voraus" refs]
    else .top]

inductive MonthCalculation where
  | ordinaryCivilMonth (differentTreatmentExcluded : Evidence)
  | independentlyAdjusted (firstTimeAfterMonth : Observation) (reason : String)
      (legallyVerifiedForThisPreciseAnchor : Evidence)
  | unknown | disputed
  deriving Repr

def ordinaryMonthBoundary? (o : Observation) : Option Moment := do
  let start ← o.when?
  let last ← (Deadlines.periodEnd start.day .event (.months 1)).toOption
  return ⟨last.lastDay.addDays 1, 0⟩

private def MonthCalculation.firstAfter (m : MonthCalculation) (start : Observation) (refs : List String) : Observation × Guard :=
  match m with
  | .ordinaryCivilMonth legal =>
    let applicable := premise "Für das konkrete Monatsintervall sind abweichende Regeln für Berechnung und Ablauf ausgeschlossen"
      legal refs
    match ordinaryMonthBoundary? start with
    | some boundary => (.occurred boundary, applicable)
    | none => (.unknown, .all [applicable, gap "Kalendarischer Anker für den gesetzlichen Monat" refs])
  | .independentlyAdjusted boundary reason legal => (boundary, .all [
      .check "Rechtsgrund für die abweichende Berechnung ist bezeichnet" !reason.isEmpty,
      ordered start boundary before "Erste Zeitmarke nach Ablauf liegt nach dem verifizierten Fristbeginn" refs,
      premise "Die maßgebliche Frist und gerichtliche oder gesetzliche Anpassung sind anhand dieses Ankers rechtlich festgelegt" legal refs])
  | .unknown => (.unknown, gap "Rechtlich maßgebliche Berechnung des gesetzlichen Monats" refs)
  | .disputed => (.disputed, premise "Maßgebliche Monatsfrist oder deren Berechnung ist streitig" .disputed refs)

structure WarningProcedure where
  firstAuthority : FirstAuthority
  actual : Option SaleWarning := none
  earlierAuthorityIndependentlyProved : Option SaleAuthority := none
  impracticable : Evidence := .unknown
  calendar : MonthCalculation := .unknown
  deriving Repr

private def WarningProcedure.warningFinding (w : WarningProcedure) (c : ProposedSale) : Guard :=
  match w.actual with
  | some n => n.timely c w.firstAuthority w.earlierAuthorityIndependentlyProved
  | none => gap "Zeitlich und inhaltlich geeignete Androhung des konkreten Verkaufs beim Eigentümer" [warningSource]

private def WarningProcedure.noWarningRequired (w : WarningProcedure) : Guard :=
  premise "Die Androhung ist in dieser konkreten Veräußerung rechtlich untunlich" w.impracticable [omitWarningSource]

private def WarningProcedure.monthFrom (w : WarningProcedure) (c : ProposedSale) (fromFirstAuthority : Bool) : Observation × Guard :=
  let source := if fromFirstAuthority then alternativeMonthSource else ordinaryMonthSource
  let refs := [source]
  let anchor := if fromFirstAuthority then w.firstAuthority.documented else
    w.actual.map (·.received) |>.getD .unknown
  let (boundary, established) := w.calendar.firstAfter anchor refs
  let route := if fromFirstAuthority then .all [w.firstAuthority.checkedTimeline c w.earlierAuthorityIndependentlyProved refs, w.noWarningRequired]
    else .all [w.warningFinding c, .deny w.noWarningRequired]
  (boundary, .all [route, established,
    ordered boundary c.saleAt Moment.noLaterThan "Verkauf ist auf eine Zeit bei oder nach dem ersten Zeitpunkt nach Fristablauf gesetzt" refs])

def warningAndStandstillRules (c : ProposedSale) (w : WarningProcedure) : List (Branch String) :=
  let required := c.ordinary [warningSource]
  let route := w.warningFinding c
  let (ordinaryEnd, ordinaryElapsed) := w.monthFrom c false
  let (alternateEnd, alternateElapsed) := w.monthFrom c true
  [branch "1234-owner-must-receive-prior-warning-indicating-the-amount" [warningSource, amountSource] c.plan
    "Der Pfandgläubiger muss dem Eigentümer vor dem Verkauf die Veräußerung androhen und den Geldbetrag bezeichnen, wegen dessen der Verkauf stattfinden soll."
    (.all [required, .deny w.noWarningRequired]) (tick c.saleAt),
   branch "1234-warning-reaches-owner-after-ordinary-sale-power" [warningSource, amountSource, earliestWarningSource] c.plan
    "Die Androhung ist nach Eintritt der Verkaufsberechtigung und vor dem konkreten Verkauf wirksam zugegangen. Sie bezeichnet den rechtlich maßgeblichen Geldbetrag."
    (.all [required, route]) (w.actual.bind (fun n => tick n.received)),
   branch "1234-first-ordinary-sale-power-is-legally-dated" [earliestWarningSource, alternativeMonthSource] c.plan
    "Der erste Eintritt der konkreten Verkaufsberechtigung ist als Zeitanker rechtlich festgestellt."
    (.all [required, w.firstAuthority.checkedTimeline c w.earlierAuthorityIndependentlyProved [earliestWarningSource, alternativeMonthSource]])
    (tick w.firstAuthority.documented),
   branch "1234-impracticable-warning-may-be-omitted" [omitWarningSource] c.plan
    "Die konkret untunliche Androhung darf in diesem Verwertungsverfahren unterbleiben."
    (.all [required, w.noWarningRequired]) (tick c.saleAt),
   branch "1234-one-civil-month-has-elapsed-since-the-warning" [ordinaryMonthSource] c.plan
    "Beim geplanten Verkauf ist der maßgebliche Monat seit dieser rechtlich wirksamen Androhung verstrichen."
    (.all [required, ordinaryElapsed]) (tick ordinaryEnd),
   branch "1234-impracticable-warning-month-has-elapsed-since-first-authority" [alternativeMonthSource] c.plan
    "Bei der untunlichen Androhung ist der Monat seit dem ersten nachgewiesenen Eintritt der Verkaufsberechtigung beim geplanten Verkauf verstrichen."
    (.all [required, alternateElapsed]) (tick alternateEnd)]

structure PublicAuctionPlan where
  pledge : PledgeKey
  sale : String
  executor : String
  atTime : Observation
  mode : AuctionMode
  implementsLegallyPublicAuction : Evidence := .unknown
  deriving Repr

private def PublicAuctionPlan.scope (a : PublicAuctionPlan) (c : ProposedSale) (refs : List String) : Guard :=
  .all [c.ordinary refs,
    .check "Versteigerung, Pfandsache und handelnde Person sind für die konkrete Veräußerung bezeichnet"
      (a.pledge == c.key && a.sale == c.plan && !a.executor.isEmpty),
    ordered a.atTime c.saleAt same "Geplante oder tatsächliche Versteigerung gehört zur maßgeblichen Zeit des Verkaufs" refs,
    premise "Konkrete Durchführung ist als rechtlich öffentliche Versteigerung eingeordnet" a.implementsLegallyPublicAuction refs]

def saleFormRules (c : ProposedSale) (a : Option PublicAuctionPlan := none)
    (market : Option PledgeProtectionAndSubstitution.AtMarketPrice := none) : List (Branch String) :=
  let statutory := c.ordinary [publicAuctionSource]
  let actualAuction := match a with
    | some plan => .all [plan.scope c [publicAuctionSource], plan.mode.qualified]
    | none => gap "Rechtlich öffentliche Versteigerung des genau bezeichneten Pfandes" [publicAuctionSource]
  let freeHand := match market with
    | some m =>
      let parties : PledgeProtectionAndSubstitution.PartiesAt := ⟨c.authority.security, c.pledgor, c.pledgorForThisSecurity⟩
      (PledgeProtectionAndSubstitution.freeHandMethodRule parties c.plan m).guard
    | none => gap "Börsen- oder Marktpreis, laufender Preis und Befugnis der Verkaufsperson" [freeHandSource]
  let time := tick c.saleAt
  [branch "1235-ordinary-form-for-pledge-sale-is-public-auction" [publicAuctionSource] c.plan
    "Die gesetzliche Regelform dieses Pfandverkaufs ist die öffentliche Versteigerung."
    statutory time,
   branch "1235-actual-method-qualifies-as-public-auction" [publicAuctionSource] c.plan
    "Für die konkret vorgesehene öffentliche Versteigerung sind ihre Einordnung und die zulässige Versteigerungsart belegt."
    (.all [statutory, actualAuction]) time,
   branch "1235-market-price-allows-free-hand-method-under-1221" [freeHandSource, PledgeProtectionAndSubstitution.freeHandSource] c.plan
    "§ 1221 trägt im geprüften Marktpreisfall die freihändige Verkaufsweise zum laufenden Preis durch die befugte Person."
    (.all [c.ordinary [freeHandSource], freeHand]) time]

def auctionModeRules (c : ProposedSale) (a : PublicAuctionPlan) : List (Branch String) :=
  let physical := match a.mode with
    | .onsite .. | .hybrid .. => Guard.top
    | .virtual .. => .bottom
    | .unknown => gap "Versteigerungsart erfordert einen geeigneten physischen Versteigerungsort" [suitableVenueSource]
    | .disputed => premise "Ob diese Versteigerungsart einen physischen Ort erfordert, ist streitig" .disputed [suitableVenueSource]
  let public := a.scope c [onSiteSource, virtualSource, hybridSource, suitableVenueSource]
  let conditions := Guard.all [public, a.mode.qualified]
  let t := tick a.atTime
  [branch "1236-physical-onsite-auction-conditions-established" [onSiteSource, SelfHelpSale.onsiteSource] c.plan
    "Die konkrete Präsenzversteigerung findet ausschließlich am bezeichneten Versteigerungsort statt."
    (.all [conditions, premise "Präsenzversteigerung ausschließlich vor Ort ist rechtlich belegt" (a.mode.kind .onsite) [onSiteSource]]) t,
   branch "1236-synchronous-virtual-auction-conditions-established" [virtualSource, SelfHelpSale.virtualSource] c.plan
    "Die konkrete virtuelle öffentliche Versteigerung ermöglicht gleichzeitige elektronische Beteiligung ohne physische Präsenz am Versteigerungsort."
    (.all [conditions, premise "Virtuelle öffentliche Versteigerung ist rechtlich belegt" (a.mode.kind .virtual) [virtualSource]]) t,
   branch "1236-hybrid-auction-conditions-established" [hybridSource, SelfHelpSale.hybridSource] c.plan
    "Die öffentliche Versteigerung am bezeichneten Ort eröffnet gleichzeitig elektronische Teilnahme ohne physische Präsenz am Ort."
    (.all [conditions, premise "Hybride öffentliche Versteigerung ist rechtlich belegt" (a.mode.kind .hybrid) [hybridSource]]) t,
   branch "1236-physical-auction-venue-is-suitable" [suitableVenueSource, SelfHelpSale.venueSource] c.plan
    "Der Ort der Präsenz- oder Hybridversteigerung ist rechtlich für diese Versteigerung geeignet."
    (.all [conditions, physical]) t]

structure PublicDisclosure where
  pledge : PledgeKey
  announcement : Announcement
  deriving Repr

private def PublicDisclosure.base (d : PublicDisclosure) (c : ProposedSale) (a : PublicAuctionPlan) : Guard :=
  let refs := [publicItemSource]
  let n := d.announcement
  .all [a.scope c refs,
    .check "Öffentliche Bekanntmachung gehört genau zu dieser Pfandsache, Forderung, handelnden Person und Versteigerung"
      (d.pledge == c.key && n.sale.thing == c.key.object.thing && n.sale.id == c.plan && n.sale.actor == a.executor &&
        n.sale.debt.obligation == c.authority.claim),
    match tick a.atTime with
    | some t => .all [n.published.observed t "Öffentliche Bekanntmachung der konkreten Versteigerung" refs,
        .check "Die Terminmarke der Bekanntmachungsakte ist diejenige der bezeichneten Versteigerung" (n.sale.when == t),
        if n.published.atTime == t then premise "Rechtlich liegt die Veröffentlichung vor der Versteigerung, auch bei gleicher Zeitmarke"
          n.aheadOfEventAtSameTick refs else .top]
    | none => gap "Zeitmarke für konkrete Veröffentlichung und Versteigerung" refs,
    premise "Bekanntmachung genau dieser Versteigerung ist öffentlich erfolgt" n.publicForThisAuction refs]

private def PublicDisclosure.time (d : PublicDisclosure) (a : PublicAuctionPlan) : Guard :=
  let refs := [publicTimeSource]
  d.announcement.time.checked "Versteigerungstermin in der konkreten Bekanntmachung" refs
    (fun advertised => match tick a.atTime with
      | some t => .check "Der veröffentlichte Zeitpunkt ist der Zeitpunkt dieser Versteigerung" (advertised == some t)
      | none => gap "Zeitpunkt der bezeichneten Versteigerung" refs)

def publicAnnouncementRules (c : ProposedSale) (a : PublicAuctionPlan) (d : PublicDisclosure) : List (Branch String) :=
  let base := d.base c a
  let n := d.announcement
  let described := premise "Die öffentliche Bekanntmachung bezeichnet die konkret zu versteigernde Sache allgemein" n.generallyDesignatesThing [publicItemSource]
  let time := d.time a
  let place := n.requiredVenue a.mode
  let access := n.requiredAccess a.mode
  let withVenue := match a.mode with
    | .onsite .. | .hybrid .. => Guard.top
    | .virtual .. => .bottom
    | .unknown => gap "Konkrete Versteigerungsart mit physischem Ort" [publicVenueSource]
    | .disputed => premise "Konkrete Versteigerungsart oder physischer Ort ist streitig" .disputed [publicVenueSource]
  let withAccess := match a.mode with
    | .virtual .. | .hybrid .. => Guard.top
    | .onsite .. => .bottom
    | .unknown => gap "Konkrete Versteigerungsart mit elektronischem Zugang" [publicAccessSource]
    | .disputed => premise "Konkrete Versteigerungsart oder elektronischer Zugang ist streitig" .disputed [publicAccessSource]
  let t := some n.published.atTime
  [branch "1237-public-announcement-generally-identifies-the-thing" [publicItemSource, SelfHelpSale.noticeItemSource] c.plan
    "Die zu versteigernde Sache ist in der öffentlichen Bekanntmachung allgemein bezeichnet."
    (.all [base, described]) t,
   branch "1237-public-announcement-specifies-the-actual-time" [publicTimeSource, SelfHelpSale.noticeTimeSource] c.plan
    "Die öffentliche Bekanntmachung bezeichnet den Zeitpunkt dieser Versteigerung."
    (.all [base, time]) t,
   branch "1237-public-announcement-specifies-required-physical-venue" [publicVenueSource, SelfHelpSale.noticeVenueSource] c.plan
    "Der konkrete Versteigerungsort ist für die Präsenz- oder Hybridversteigerung öffentlich bekannt gemacht."
    (.all [base, withVenue, place]) t,
   branch "1237-public-announcement-specifies-required-electronic-access" [publicAccessSource, SelfHelpSale.noticeAccessSource] c.plan
    "Die Zugangsdaten der virtuellen Teilnahme sind für die virtuelle oder hybride öffentliche Versteigerung bekanntgemacht."
    (.all [base, withAccess, access]) t,
   branch "1237-complete-public-announcement-for-the-auction-kind" [publicItemSource, publicTimeSource, publicVenueSource, publicAccessSource] c.plan
    "Die öffentliche Bekanntmachung enthält die allgemeine Bezeichnung der Sache, den Termin und die für diese Versteigerungsart erforderlichen Orts- und Zugangsdaten."
    (.all [base, described, time, place, access]) t]

inductive RecipientRole where
  | owner (ownerAtLegallyRelevantTime : Evidence)
  | thirdRight (right : String) (holdsRightOnPledgeAtLegallyRelevantTime : Evidence)
  | outside | unknown | disputed
  deriving Repr

structure IndividualNotice where
  pledge : PledgeKey
  sale : String
  party : String
  role : RecipientRole
  noticeReceived : Observation := .unknown
  legalNotificationWithNecessaryDetails : Evidence := .unknown
  timelyNotificationAtSameMark : Evidence := .unknown
  individuallyImpracticable : Evidence := .unknown
  deriving Repr

def personalAuctionNoticeRules (c : ProposedSale) (a : PublicAuctionPlan) (n : IndividualNotice) : List (Branch String) :=
  let (src, role) := match n.role with
    | .owner e => (ownerNoticeSource, premise "Diese Person ist zum rechtlich maßgeblichen Zeitpunkt Eigentümer der Pfandsache" e [ownerNoticeSource])
    | .thirdRight right e => (thirdRightNoticeSource, .all [.check "Konkretes Recht des Dritten an der Pfandsache ist bezeichnet" !right.isEmpty,
        premise "Diese Person hat das bezeichnete Recht am Pfand im rechtlich maßgeblichen Zeitpunkt" e [thirdRightNoticeSource]])
    | .outside => (thirdRightNoticeSource, .bottom)
    | .unknown => (thirdRightNoticeSource, gap "Eigentümerstellung oder eigenes Recht an der Sache" [ownerNoticeSource, thirdRightNoticeSource])
    | .disputed => (thirdRightNoticeSource, premise "Eigentums- oder Drittrechtsstellung des Empfängers ist streitig"
        .disputed [ownerNoticeSource, thirdRightNoticeSource])
  let refs := [src, impracticablePrivateNoticeSource]
  let identity := Guard.all [a.scope c refs,
    .check "Persönliche Nachricht betrifft genau die identifizierte Person und Versteigerung"
      (n.pledge == c.key && n.sale == c.plan && !n.party.isEmpty)]
  let scope := Guard.all [identity, role]
  let exception := premise "Die besondere Benachrichtigung gerade dieser Person ist untunlich" n.individuallyImpracticable refs
  let duty := Guard.all [scope, .deny exception]
  let observed := n.noticeReceived.seen c.asOf "Zugeordneter Empfang der persönlichen Nachricht" refs
  let provided := Guard.all [observed,
    strictlyOrdered n.noticeReceived a.atTime n.timelyNotificationAtSameMark
      "Diese besondere Nachricht über die geplante Versteigerung geht vor ihr zu" refs,
    premise "Persönliche Nachricht über den konkreten Versteigerungsvorgang erfüllt die eigenständig geprüften Inhaltsanforderungen"
      n.legalNotificationWithNecessaryDetails refs]
  [branch "1237-must-notify-the-identified-owner-or-third-right-holder" [src] n.party
    "Die bezeichnete Person ist wegen ihrer tatsächlichen Eigentums- oder Drittrechtsstellung besonders von der Versteigerung zu benachrichtigen."
    duty (tick a.atTime),
   branch "1237-identified-person-actually-received-an-auction-message" [src] n.party
    "Der tatsächliche Empfang einer der Versteigerung zugeordneten Nachricht durch die bezeichnete Person ist belegt."
    (.all [identity, observed]) (tick n.noticeReceived),
   branch "1237-identified-person-actually-received-valid-auction-notice" [src] n.party
    "Die besondere Nachricht über diese Versteigerung ist der bezeichneten Person rechtswirksam zugegangen."
    (.all [scope, provided]) (tick n.noticeReceived),
   branch "1237-personal-notice-is-impracticable-for-this-recipient" [impracticablePrivateNoticeSource] n.party
    "Die konkret untunliche besondere Benachrichtigung darf für genau diese Person unterbleiben."
    (.all [scope, exception]) (tick a.atTime)]

private def date (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip 2030 month day, 0⟩
private def onDay (month : Std.Time.Month.Ordinal) (day : Std.Time.Day.Ordinal) : Observation := .occurred (date month day)
private def assessed := date 3 20
private def creditor := "Greta"
private def pledgor := "Malik"
private def debtor := "Lea"
private def object : MovablesTitle.Object := ⟨⟨"Bewegliche Pfandsache M20", .movable⟩, none⟩
private def claim := "Gesicherte Geldforderung N24"
private def foreignPledge : PledgeKey := ⟨"Fremde Pfandbestellung Z", ⟨"Andere Sache", none⟩⟩

private def pledge : MovablePledges.PledgeCase := {
  context := ⟨"Pfand M31", object, pledgor, creditor, assessed, .yes,
    [⟨object.key, date 1 12, .before, .ownership pledgor, .yes⟩,
     ⟨object.key, date 1 12, .before, .directPossession pledgor, .yes⟩,
     ⟨object.key, date 1 12, .atTime, .directPossession creditor, .yes⟩]⟩
  claim := ⟨claim, debtor, creditor, .yes, .present .yes⟩
  agreement := ⟨⟨object.key, pledgor, creditor, onDay 1 11, .yes⟩, claim, .yes, .yes⟩
  route := .delivery ⟨⟨object.key, pledgor, creditor, onDay 1 12, .yes⟩, .pledgor, .yes, .yes⟩ }

private def due := onDay 1 20
private def saleDate := onDay 3 1
private def authorityAt (t : Observation) : SaleAuthority := ⟨⟨pledge, .byOwner, t, creditor, .yes⟩,
  { pledge := pledge.context.id, claim, exactClaimStillSecuredInThisReview := .yes }, .originallyForMoney .yes,
  ⟨claim, claim, .part, ⟨8000, "Cent"⟩, due, .yes⟩⟩
private def sale (t : Observation := saleDate) : ProposedSale := ⟨authorityAt t, "Konkreter Verkauf P31", t, pledgor,
  .yes, .yes, ⟨7500, "Cent"⟩, .yes⟩
private def regular := sale saleDate
private def title : EnforcementTitle := ⟨regular.key, regular.plan, "Vollstreckbarer Titel T31", "Eigentümerin Gisa",
  onDay 2 11, .yes, .yes⟩
private def first := FirstAuthority.mk due .yes
private def warning : SaleWarning := ⟨regular.key, regular.plan, "Eigentümerin Gisa am Tag des Zugangs", creditor,
  onDay 1 31, ⟨7500, "Cent"⟩, .yes, .yes, .yes, .unknown, .unknown⟩
private def validWarning : WarningProcedure := {
  firstAuthority := first
  actual := some warning
  impracticable := .no
  calendar := .ordinaryCivilMonth .yes }
private def withoutWarning : WarningProcedure := { validWarning with actual := none, impracticable := .yes }
private def warningTooEarly : WarningProcedure := { validWarning with actual := some { warning with received := onDay 1 19 } }
private def warningToNonowner : WarningProcedure := { validWarning with actual := some { warning with recipientWasOwnerForThisNotice := .no } }
private def warningWithWrongAmount : WarningProcedure := { validWarning with actual := some { warning with communicatedAmount := ⟨8000, "Cent"⟩ } }
private def independentlyLater : WarningProcedure := { validWarning with
  firstAuthority := { first with legallyCompleteHistory := .unknown }
  earlierAuthorityIndependentlyProved := some (authorityAt (onDay 1 22)) }
private def earlierAuthority : SaleAuthority := { authorityAt (onDay 1 18) with
  maturity := ⟨claim, claim, .part, ⟨8000, "Cent"⟩, onDay 1 16, .yes⟩ }
private def contradictoryOrder : WarningProcedure := { warningTooEarly with earlierAuthorityIndependentlyProved := some earlierAuthority }
private def inconsistentFirstDespiteLaterWarning : WarningProcedure := { validWarning with earlierAuthorityIndependentlyProved := some earlierAuthority }
private def inconsistentFirstForOmittedWarning : WarningProcedure := { withoutWarning with earlierAuthorityIndependentlyProved := some earlierAuthority }

private def onsite : PublicAuctionPlan := ⟨regular.key, regular.plan, "Fachversteigerer Jan", saleDate,
  .onsite "Versteigerungsraum R1" .yes .yes, .yes⟩
private def virtual : PublicAuctionPlan := { onsite with mode := .virtual "Elektronischer Zugang Z9" .yes .yes }
private def hybrid : PublicAuctionPlan := { onsite with mode := .hybrid "Versteigerungsraum R1" "Elektronischer Zugang Z9" .yes .yes }
private def market : PledgeProtectionAndSubstitution.AtMarketPrice := ⟨regular.key, regular.plan, "Öffentlich ermächtigte Person D",
  saleDate, ⟨8500, "Cent"⟩, ⟨8500, "Cent"⟩, .yes, .auctioneer .yes⟩
private def asTick (o : Observation) : Tick := (tick o).getD 0
private def publicationOf (a : PublicAuctionPlan)
    (venue access : Obligations.Datum (Option String)) : PublicDisclosure :=
  let claimKey : CreditorDefault.Performance := ⟨claim, "Geld", "Gesicherte Forderung", debtor, creditor⟩
  ⟨regular.key, {
    sale := ⟨claimKey, regular.key.object.thing, a.sale, a.executor, asTick a.atTime⟩
    published := ⟨"Öffentliche Bekanntmachung B1", asTick (onDay 2 21), .yes⟩
    publicForThisAuction := .yes
    generallyDesignatesThing := .yes
    time := .found (tick a.atTime)
    venue, access }⟩
private def onsitePublication := publicationOf onsite (.found (some "Versteigerungsraum R1")) (.found none)
private def virtualPublication := publicationOf virtual (.found none) (.found (some "Elektronischer Zugang Z9"))
private def hybridPublication := publicationOf hybrid (.found (some "Versteigerungsraum R1")) (.found (some "Elektronischer Zugang Z9"))
private def hybridWithoutCorrectElectronicAccess := publicationOf hybrid (.found (some "Versteigerungsraum R1")) (.found (some "Anderer Zugang"))
private def privateNotice : IndividualNotice := ⟨regular.key, regular.plan, "Eigentümerin Gisa", .owner .yes,
  onDay 2 24, .yes, .unknown, .no⟩
private def thirdRightNotice : IndividualNotice := { privateNotice with
  party := "Drittrechtsinhaber Henning", role := .thirdRight "Fremdes Pfandrecht F11" .yes }
private def receivedWithDetailsOpen : IndividualNotice := { privateNotice with
  legalNotificationWithNecessaryDetails := .unknown, individuallyImpracticable := .unknown }

private def findBranch (xs : List (Branch String)) (id : String) : Option (Branch String) := xs.find? (·.id == id)
private def supports (xs : List (Branch String)) (id : String) : Bool := ((findBranch xs id).map (·.supported)).getD false
private def refutes (xs : List (Branch String)) (id : String) : Bool := ((findBranch xs id).map (·.guard.established false)).getD false
private def openBy (xs : List (Branch String)) (id : String) : Bool :=
  ((findBranch xs id).map (fun b => !b.supported && !(b.guard.established false))).getD false
private def disputedBy (xs : List (Branch String)) (id : String) : Bool :=
  ((findBranch xs id).map (fun b => (b.guard.gaps).any (·.evidence == .disputed))).getD false
private def effect (xs : List (Branch String)) (id : String) : Option Tick := (findBranch xs id).bind (·.eventAt)

private def titleBranch := "1233-enforcement-procedure-available-with-title-against-owner"
private def warningBranch := "1234-warning-reaches-owner-after-ordinary-sale-power"
private def firstAuthorityBranch := "1234-first-ordinary-sale-power-is-legally-dated"
private def warnedMonthBranch := "1234-one-civil-month-has-elapsed-since-the-warning"
private def omittedMonthBranch := "1234-impracticable-warning-month-has-elapsed-since-first-authority"
private def freeHandBranch := "1235-market-price-allows-free-hand-method-under-1221"
private def onsiteBranch := "1236-physical-onsite-auction-conditions-established"
private def virtualBranch := "1236-synchronous-virtual-auction-conditions-established"
private def hybridBranch := "1236-hybrid-auction-conditions-established"
private def physicalVenueBranch := "1236-physical-auction-venue-is-suitable"
private def publicGuardBranch := "1237-complete-public-announcement-for-the-auction-kind"
private def physicalNoticeReceiptBranch := "1237-identified-person-actually-received-an-auction-message"
private def noticeDeliveredBranch := "1237-identified-person-actually-received-valid-auction-notice"
private def noticeDutyBranch := "1237-must-notify-the-identified-owner-or-third-right-holder"
private def noticeExcuseBranch := "1237-personal-notice-is-impracticable-for-this-recipient"

set_option maxRecDepth 8192 in
theorem aTitleRouteRequiresAnEnforceableTitleAgainstTheRelevantOwner :
    supports (procedureRouteRules regular (some title)) titleBranch = true ∧
    refutes (procedureRouteRules regular (some { title with titleEnforceableAgainstLegallyRelevantOwner := .no })) titleBranch = true ∧
    refutes (procedureRouteRules regular (some { title with enforceableAt := onDay 3 2 })) titleBranch = true ∧
    openBy (procedureRouteRules regular) titleBranch = true ∧
    supports (procedureRouteRules { regular with statutoryOrdinaryProcedureApplies := .no } (some title)) titleBranch = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem warningMustFollowAuthorityAndReachTheOwnerWithTheRelevantAmount :
    supports (warningAndStandstillRules regular validWarning) warningBranch = true ∧
    refutes (warningAndStandstillRules regular warningTooEarly) warningBranch = true ∧
    refutes (warningAndStandstillRules regular warningToNonowner) warningBranch = true ∧
    refutes (warningAndStandstillRules regular warningWithWrongAmount) warningBranch = true ∧
    supports (warningAndStandstillRules regular independentlyLater) warningBranch = true ∧
    disputedBy (warningAndStandstillRules regular contradictoryOrder) warningBranch = true ∧
    supports (warningAndStandstillRules regular inconsistentFirstDespiteLaterWarning) warningBranch = true ∧
    disputedBy (warningAndStandstillRules regular inconsistentFirstDespiteLaterWarning) firstAuthorityBranch = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem theMonthEndsAtItsOwnBoundaryDependingOnWhetherWarningIsImpracticable :
    supports (warningAndStandstillRules regular validWarning) warnedMonthBranch = true ∧
    (effect (warningAndStandstillRules regular validWarning) warnedMonthBranch == tick (onDay 3 1)) = true ∧
    refutes (warningAndStandstillRules (sale (onDay 2 28)) validWarning) warnedMonthBranch = true ∧
    supports (warningAndStandstillRules (sale (onDay 2 21)) withoutWarning) omittedMonthBranch = true ∧
    refutes (warningAndStandstillRules (sale (onDay 2 20)) withoutWarning) omittedMonthBranch = true ∧
    openBy (warningAndStandstillRules regular { validWarning with calendar := .unknown }) warnedMonthBranch = true ∧
    openBy (warningAndStandstillRules regular { withoutWarning with firstAuthority := { first with legallyCompleteHistory := .unknown } }) omittedMonthBranch = true ∧
    supports (warningAndStandstillRules regular inconsistentFirstDespiteLaterWarning) warnedMonthBranch = true ∧
    disputedBy (warningAndStandstillRules (sale (onDay 2 21)) inconsistentFirstForOmittedWarning) omittedMonthBranch = true ∧
    openBy (warningAndStandstillRules (sale (onDay 2 21)) inconsistentFirstForOmittedWarning) omittedMonthBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem publicAuctionVariantsAndFreeHandMethodHaveSeparateEvidence :
    supports (auctionModeRules regular onsite) onsiteBranch = true ∧
    supports (auctionModeRules regular onsite) physicalVenueBranch = true ∧
    supports (auctionModeRules regular virtual) virtualBranch = true ∧
    refutes (auctionModeRules regular virtual) physicalVenueBranch = true ∧
    supports (auctionModeRules regular hybrid) hybridBranch = true ∧
    refutes (auctionModeRules regular { hybrid with mode := .hybrid "Ort" "Zugang" .no .yes }) hybridBranch = true ∧
    refutes (auctionModeRules regular { onsite with mode := .onsite "Ort" .yes .no }) physicalVenueBranch = true ∧
    supports (saleFormRules regular none (some market)) freeHandBranch = true ∧
    refutes (saleFormRules regular none (some { market with proposedOrActualPrice := ⟨8400, "Cent"⟩ })) freeHandBranch = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem publicationDataAndPersonalNoticeCannotSubstituteForEachOther :
    supports (publicAnnouncementRules regular onsite onsitePublication) publicGuardBranch = true ∧
    supports (publicAnnouncementRules regular virtual virtualPublication) publicGuardBranch = true ∧
    supports (publicAnnouncementRules regular hybrid hybridPublication) publicGuardBranch = true ∧
    refutes (publicAnnouncementRules regular hybrid hybridWithoutCorrectElectronicAccess) publicGuardBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid privateNotice) noticeDeliveredBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid thirdRightNotice) noticeDeliveredBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid { thirdRightNotice with individuallyImpracticable := .yes }) noticeExcuseBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid { thirdRightNotice with individuallyImpracticable := .yes }) noticeDeliveredBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid { privateNotice with individuallyImpracticable := .unknown }) noticeDeliveredBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid receivedWithDetailsOpen) physicalNoticeReceiptBranch = true ∧
    openBy (personalAuctionNoticeRules regular hybrid receivedWithDetailsOpen) noticeDeliveredBranch = true ∧
    supports (personalAuctionNoticeRules regular hybrid privateNotice) noticeDutyBranch = true ∧
    openBy (personalAuctionNoticeRules regular hybrid { thirdRightNotice with individuallyImpracticable := .unknown }) noticeDutyBranch = true := by decide

private def scenario (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"OP-" ++ id, description, findings, assessed.tick?, [], issues⟩

private def calendarCases : List PackageCase := [
  scenario "1233-ORDINARY-AND-ALTERNATIVE-TITLE-ROUTE" "Für den gewöhnlichen Pfandverkauf gilt das gesetzliche Verkaufsverfahren. Daneben liegt ein vollstreckbarer Titel gerade für dieses Recht und gegen die maßgebliche Eigentümerin vor."
    (procedureRouteRules regular (some title)),
  scenario "1233-ENFORCEABLE-TITLE-AGAINST-OTHER-PERSON" "Der Titel trägt nach gesonderter Prüfung keine Vollstreckung gegen die für diesen Verkauf relevante Eigentümerin."
    (procedureRouteRules regular (some { title with titleEnforceableAgainstLegallyRelevantOwner := .no })),
  scenario "1233-TITLE-NOT-YET-ENFORCEABLE" "Der Titel ist erst nach dem geplanten Verkauf vollstreckbar."
    (procedureRouteRules regular (some { title with enforceableAt := onDay 3 2 })),
  scenario "1234-WARNING-AND-MONTH-AFTER-JANUARY-31" "Die Warnung nach Eintritt der Verkaufsberechtigung erreicht die damalige Eigentümerin am 31. Januar. Der geplante Verkauf liegt am ersten Tag nach Ablauf des rechtlich bestimmten Monats."
    (warningAndStandstillRules regular validWarning),
  scenario "1234-MONTH-NOT-OVER-AT-END-OF-FEBRUARY" "Nach wirksamer Androhung am 31. Januar ist der 28. Februar noch der letzte Tag der Monatsfrist."
    (warningAndStandstillRules (sale (onDay 2 28)) validWarning),
  scenario "1234-WARNING-BEFORE-SALE-AUTHORITY" "Die beabsichtigte Verwertung ist inhaltlich zutreffend angedroht. Der Zugang liegt aber nach den Fallbelegen schon vor Eintritt der Verkaufsberechtigung."
    (warningAndStandstillRules regular warningTooEarly),
  scenario "1234-WARNING-MISDIRECTED-TO-NONOWNER" "Die bewarnte Person ist nach den konkreten Belegen nicht die für die Androhung relevante Eigentümerin."
    (warningAndStandstillRules regular warningToNonowner),
  scenario "1234-INCORRECT-AMOUNT-IN-WARNING" "Genannt sind 8000 Cent. Der rechtlich festgestellte Betrag, wegen dessen dieser Verkauf stattfinden soll, beträgt 7500 Cent."
    (warningAndStandstillRules regular warningWithWrongAmount),
  scenario "1234-PRIOR-AUTHORITY-KNOWN-WHILE-FIRST-DATE-OPEN" "Für einen Tag vor Zugang besteht die konkrete Verwertungsbefugnis unabhängig von der noch ungeklärten ersten Zeitmarke."
    (warningAndStandstillRules regular independentlyLater),
  scenario "1234-CONTRADICTORY-TEMPORAL-AUTHORITY-EVIDENCE" "Die Akte nennt eine erste Verwertungsbefugnis und andererseits für dieselbe Pfandsicherheit das Bestehen dieser Befugnis vor ihrem behaupteten ersten Eintritt."
    (warningAndStandstillRules regular contradictoryOrder),
  scenario "1234-DISPUTED-FIRST-ENTRY-DESPITE-LATER-WARNING" "Die Warnung liegt nach beiden behaupteten Eintritten. Das vor der Warnung bereits selbständig belegte Bestehen der Befugnis trägt die Warnung, das behauptete erste Datum ist streitig."
    (warningAndStandstillRules regular inconsistentFirstDespiteLaterWarning),
  scenario "1234-IMPRACTICABLE-WARNING-MONTH-FROM-LEGAL-AUTHORITY" "Die Androhung ist untunlich. Der Monat seit dem erstmals belegten Eintritt der Verwertungsbefugnis am 20. Januar ist am Verkauf zum 21. Februar verstrichen."
    (warningAndStandstillRules (sale (onDay 2 21)) withoutWarning),
  scenario "1234-IMPRACTICABILITY-DOES-NOT-REMOVE-MONTH" "Die Androhung ist untunlich. Der beabsichtigte Verkauf liegt noch am letzten Tag des Monats seit der Verkaufsberechtigung."
    (warningAndStandstillRules (sale (onDay 2 20)) withoutWarning),
  scenario "1234-DISPUTED-FIRST-ENTRY-FOR-IMPRACTICABLE-WARNING" "Die Untunlichkeit steht fest. Die Akte enthält miteinander unvereinbare Belege zum ersten Eintritt der konkreten Befugnis, sodass der Beginn der Ersatzfrist offen bleibt."
    (warningAndStandstillRules (sale (onDay 2 21)) inconsistentFirstForOmittedWarning),
  scenario "1234-MONTH-CALENDAR-REMAINS-OPEN" "Androhung und Zugang sind rechtlich belegt. Die rechtlich relevante Berechnung der Monatsfrist bleibt offen."
    (warningAndStandstillRules regular { validWarning with calendar := .unknown })]

private def auctionCases : List PackageCase := [
  scenario "1235-PUBLIC-AUCTION-IS-THE-ORDINARY-FORM" "Beim gewöhnlichen Pfandverkauf ist die öffentliche Versteigerung in ihrer konkreten Präsenzform belegt."
    (saleFormRules regular (some onsite) ++ auctionModeRules regular onsite),
  scenario "1235-FREE-HAND-AT-CURRENT-MARKET-PRICE" "Eine zur öffentlichen Versteigerung befugte Person hat für dieses Pfand einen freihändigen Verkauf zum geprüften laufenden Marktpreis vorgesehen."
    (saleFormRules regular none (some market)),
  scenario "1235-FREE-HAND-PRICE-DIFFERS-FROM-MARKET-PRICE" "Der vorgeschlagene Preis weicht vom belegten laufenden Marktpreis ab."
    (saleFormRules regular none (some { market with proposedOrActualPrice := ⟨8400, "Cent"⟩ })),
  scenario "1236-VIRTUAL-AUCTION-WITH-SYNCHRONOUS-REMOTE-PARTICIPATION" "Die bezeugte virtuelle Versteigerung sieht eine gleichzeitige elektronische Beteiligung ohne physische Anwesenheit vor."
    (auctionModeRules regular virtual),
  scenario "1236-HYBRID-AUCTION-WITH-SUITABLE-VENUE" "Die Versteigerung findet am geeigneten Veranstaltungsort statt. Die Beteiligten können gleichzeitig über den bezeichneten elektronischen Zugang teilnehmen."
    (auctionModeRules regular hybrid),
  scenario "1236-HYBRID-BIDS-NOT-SIMULTANEOUS" "Für vermeintlich hybride Teilnahme ist lediglich eine zeitversetzte Übermittlung von Geboten belegt."
    (auctionModeRules regular { hybrid with mode := .hybrid "Ort" "Zugang" .no .yes }),
  scenario "1236-ONSITE-VENUE-NOT-SUITABLE" "Die konkrete Versteigerung findet an einem Ort statt, dessen rechtliche Eignung ausdrücklich verneint ist."
    (auctionModeRules regular { onsite with mode := .onsite "Ort" .yes .no }),
  scenario "1237-COMPLETE-ONSITE-PUBLICATION" "Die öffentliche Bekanntmachung zur Präsenzversteigerung bezeichnet die Sache allgemein und nennt den zutreffenden Termin und Ort."
    (publicAnnouncementRules regular onsite onsitePublication),
  scenario "1237-COMPLETE-VIRTUAL-PUBLICATION" "Sache, Termin und richtiger elektronischer Zugang der virtuellen Versteigerung sind öffentlich bekannt gemacht."
    (publicAnnouncementRules regular virtual virtualPublication),
  scenario "1237-COMPLETE-HYBRID-PUBLICATION" "Für die hybride Versteigerung nennt die öffentliche Bekanntmachung neben Sache und Termin sowohl den Ort als auch die korrekten Zugangsdaten."
    (publicAnnouncementRules regular hybrid hybridPublication),
  scenario "1237-INCORRECT-ELECTRONIC-ACCESS-IN-HYBRID-PUBLICATION" "Öffentlich genannt sind Sache, Termin und Ort. Der verbreitete elektronische Zugang gehört nicht zu der konkret beabsichtigten Hybridversteigerung."
    (publicAnnouncementRules regular hybrid hybridWithoutCorrectElectronicAccess ++ personalAuctionNoticeRules regular hybrid privateNotice),
  scenario "1237-BOTH-OWNER-AND-THIRD-RIGHT-HOLDER-PERSONALLY-NOTIFIED" "Neben der öffentlichen Bekanntmachung sind die bezeugte Eigentümerin und ein für diese Sache belegter Drittrechtsinhaber jeweils besonders benachrichtigt."
    (publicAnnouncementRules regular hybrid hybridPublication ++ personalAuctionNoticeRules regular hybrid privateNotice ++
      personalAuctionNoticeRules regular hybrid thirdRightNotice),
  scenario "1237-IMPRACTICABLE-INDIVIDUAL-NOTICE" "Nur die persönliche Mitteilung an den Drittrechtsinhaber ist untunlich. Die öffentliche Bekanntmachung und die Benachrichtigung der Eigentümerin werden getrennt geprüft."
    (publicAnnouncementRules regular hybrid hybridPublication ++ personalAuctionNoticeRules regular hybrid privateNotice ++
      personalAuctionNoticeRules regular hybrid { thirdRightNotice with individuallyImpracticable := .yes }),
  scenario "1237-UNKNOWN-PRACTICABILITY-FOR-THIRD-RIGHT-HOLDER" "Das betreffende Drittrecht ist belegt. Die rechtliche Tunlichkeit der besonderen Benachrichtigung bleibt in der Akte offen."
    (personalAuctionNoticeRules regular hybrid { thirdRightNotice with individuallyImpracticable := .unknown }),
  scenario "1237-ACTUAL-RECEIPT-SEPARATE-FROM-VALIDITY" "Die Eigentümerin hat die der Versteigerung zugeordnete Nachricht erhalten. Inhaltliche Tauglichkeit und Tunlichkeit der besonderen Benachrichtigung bleiben offen."
    (personalAuctionNoticeRules regular hybrid receivedWithDetailsOpen)]

def package : Package :=
  ⟨"ordinary-pledge-sale-procedure", "Pfandverkaufsverfahren, Androhung, Monatsfrist und Bekanntmachung nach §§ 1233–1237 BGB",
    calendarCases ++ auctionCases⟩

end GermanLegalLean.BGB.OrdinaryPledgeSaleProcedure
