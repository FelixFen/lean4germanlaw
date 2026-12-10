import GermanLegalLean.Statutes.BGB.LeaseOperatingStatements
import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp
import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements

namespace GermanLegalLean.BGB.OperatingCostChanges

open AvoidanceGrounds (Moment Observation)
open Deadlines (Date dateText)
open LeaseNoticeEvidence (Access)
open LeaseObligationsAndRentReduction (LeaseRef)
open LeaseOperatingCosts (BillingAgreement OperatingCostReview)
open LeaseOperatingStatements (AccountingPeriod BillDelivery)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow closeOfFollowingMonth)
open Obligations (Datum)
open ResidentialRentAgreements (Scope IncreaseBasis ProtectedRentClause premise missing issue)

abbrev flatIncreaseSource := "bgb.560.1.1.agreed-flat-rate-increase-by-text-declaration"
abbrev explanationSource := "bgb.560.1.2.state-and-explain-the-reallocation-ground"
abbrev ordinaryDateSource := "bgb.560.2.1.apportioned-increase-from-second-following-month"
abbrev retroSource := "bgb.560.2.2.retroactive-cost-rise-from-rise-subject-to-prior-calendar-year"
abbrev knowledgeSource := "bgb.560.2.2.issue-within-three-months-of-actual-knowledge"
abbrev lowerFlatSource := "bgb.560.3.1.reduce-flat-rate-from-the-cost-reduction"
abbrev lowerNoticeSource := "bgb.560.3.2.promptly-inform-tenant-of-the-reduction"
abbrev advancesSource := "bgb.560.4.1.either-party-may-adjust-advances-in-text-after-accounting"
abbrev economySource := "bgb.560.5.1.observe-economic-efficiency"
abbrev protectionSource := "bgb.560.6.1.adverse-agreement-ineffective"

private def onOrBefore (a b : Date) : Bool := (compare a b).isLE
private def before (a b : Date) : Bool := (compare a b).isLT

private def whenKnown (o : Observation) (source label : String) (read : Moment → Guard) : Guard :=
  match o with
  | .occurred time => read time
  | .absent => premise source label .no
  | .unknown => missing source label
  | .disputed => premise source label .disputed

structure ChargeScope where
  agreement : BillingAgreement
  operatingCost : OperatingCostReview
  costAndContractLegallyConnected : Evidence := .unknown
  economicallyEfficientForThisChange : Evidence := .unknown
  deriving Repr

def ChargeScope.bound (c : ChargeScope) (s : Scope) (source : String) : Guard := .all [
  (IncreaseBasis.operatingCosts560).appliesInScope s,
  premise source "Die abgerechnete Kostenart gehört zu der gerade geprüften Vereinbarung" c.costAndContractLegallyConnected,
  c.operatingCost.meetsStatutoryDefinition s.lease,
  match s.atTime.tick? with
  | some time => .all [c.agreement.context s.lease time source,
    .check "Bezugspunkt des Kostenbefunds liegt bis zum Prüfzeitpunkt" (c.operatingCost.assessedAt ≤ time)]
  | none => missing source "Zeitliche Zuordnung der Kostenvereinbarung"]

def ChargeScope.economy (c : ChargeScope) : Guard := premise economySource
  "Die konkrete Veränderung der Betriebskosten hält den Grundsatz der Wirtschaftlichkeit ein"
  c.economicallyEfficientForThisChange

def ChargeScope.flat (c : ChargeScope) (s : Scope) (source : String) : Guard := .all [c.bound s source,
  match c.agreement.mode with
  | .flatRate => premise source "Der Vertrag weist die Betriebskosten gesondert als wirksame Pauschale aus"
      c.agreement.permittedUnderOtherProvisions
  | .advance | .other => .bottom
  | .unknown => missing source "Betriebskostenpauschale nach der konkreten Vereinbarung"
  | .disputed => premise source "Vereinbarung einer Betriebskostenpauschale ist streitig" .disputed]

inductive Side where
  | landlord | tenant
  deriving BEq, Repr

structure Communication where
  lease : LeaseRef
  change : String
  id : String
  side : Side
  actor : String
  addressee : String
  made : Observation := .unknown
  received : Observation := .unknown
  access : Option Access := none
  text : Form.DeclarationFacts := {}
  deriving Repr

private def Communication.issueInAccessFile (n : Communication) (s : Scope) : Option Tick :=
  match n.access with
  | some (.assessed e) =>
    if e.declaration == n.id && e.addressee == n.addressee && e.assignmentLegallyEstablished == .yes &&
        e.stamp.occurred == .yes then some e.stamp.madeAt else none
  | some (.fromReceipt r) =>
    if r.declaration == n.id && r.addressee == n.addressee && r.declarationMade == .yes &&
        r.madeAt ≤ r.asOf && (s.atTime.tick?.any (r.asOf ≤ ·)) then some r.madeAt else none
  | none => none

def Communication.withIssue (n : Communication) (s : Scope) (source : String) (read : Moment → Guard) : Guard :=
  let certified := n.issueInAccessFile s
  whenKnown n.made source "Abgabe der konkret bezeichneten Erklärung" fun issued =>
    if certified.any (fun time => issued.tick? != some time) then
      premise source "Die Abgabezeit im Fall und im zugeordneten Zugangsbeleg ist widersprüchlich" .disputed
    else .all [n.made.seen s.atTime "Abgabe gerade dieser Erklärung über Betriebskosten" [source],read issued]

def Communication.delivered (n : Communication) (l : LeaseRef) (id : String) (s : Scope) (source : String) : Guard := .all [
  if n.lease == l && n.change == id then .check "Die konkrete Erklärung ist bezeichnet" !n.id.isEmpty
  else missing source "Erklärung betrifft dieselbe Kostenänderung und dasselbe Mietverhältnis",
  (match n.side with
   | .landlord => .check "Vermieter erklärt gegenüber dem Mieter" (n.actor == l.landlord && n.addressee == l.tenant)
   | .tenant => .check "Mieter erklärt gegenüber dem Vermieter" (n.actor == l.tenant && n.addressee == l.landlord)),
  n.withIssue s source fun issued =>
    whenKnown n.received source "Tatsächlicher Zugang der konkret bezeichneten Erklärung" fun actual =>
      let observed := Guard.all [n.received.seen s.atTime "Tatsächlicher Zugang der konkret bezeichneten Erklärung" [source],
        s.during n.made source,s.during n.received source]
      match s.atTime.tick?,actual.tick? with
      | some reviewed,some entered =>
        let (legal, proven) := Access.recorded n.access n.id n.addressee reviewed source
        .all [legal, match proven with
          | some proved =>
            if proved == entered && issued.noLaterThan actual then observed
            else premise source "Fallzugang und rechtlich geprüfte Abgabe- und Zugangsfolge stimmen nicht überein" .disputed
          | none => .all [observed,missing source "Rechtlicher Zugang derselben Erklärung beim zugeordneten Empfänger"]]
      | _,_ => .all [observed,missing source "Zivilkalenderdaten für Abgabe und Zugang"]]

def Communication.textForm (n : Communication) : Guard := Form.textForm {declarations := .single n.text}

structure MonthlyChange where
  id : String
  agreement : String
  charge : String
  decided : Observation := .unknown
  operativeDay : Datum Date := .unknown
  formerTenantShareCents : Datum Nat := .unknown
  changedTenantShareCents : Datum Nat := .unknown
  realChangeRelatesToIdentifiedOperatingCosts : Evidence := .unknown
  allowanceUsesMatchingCostsAndShares : Evidence := .unknown
  deriving Repr

def MonthlyChange.bound (m : MonthlyChange) (c : ChargeScope) (s : Scope) (source : String) : Guard := .all [
  c.flat s source,
  if m.agreement == c.agreement.id && m.charge == c.operatingCost.cost.id then .check "Der Änderungsvorgang ist bezeichnet" !m.id.isEmpty
  else missing source "Die Änderung betrifft die konkret geprüfte Betriebskostenposition und Pauschale",
  m.decided.seen s.atTime "Der konkrete Kostenvorgang ist rechtlich festgestellt" [source],
  premise source "Die bezifferte Änderung beruht auf den tatsächlich erhöhten oder ermäßigten Betriebskosten"
    m.realChangeRelatesToIdentifiedOperatingCosts,
  premise source "Die auf den Mieter entfallenden Beträge sind auf vergleichbarer Basis und mit rechtlich festgestelltem Anteil berechnet"
    m.allowanceUsesMatchingCostsAndShares]

def MonthlyChange.withShares (m : MonthlyChange) (source : String) (read : Nat → Nat → Guard) : Guard :=
  m.formerTenantShareCents.checked "Bisher auf diese Wohnung entfallender monatlicher Teil der Kosten" [source] fun former =>
    m.changedTenantShareCents.checked "Geänderter monatlicher Kostenanteil der Wohnung" [source] fun after => read former after

structure FlatIncrease where
  charge : ChargeScope
  change : MonthlyChange
  statement : Communication
  increaseMonthlyCents : Datum Nat := .unknown
  permittedByContractForThisExtent : Evidence := .unknown
  statesTheCostGround : Evidence := .unknown
  explainsTheConcreteReallocationGround : Evidence := .unknown
  deriving Repr

def FlatIncrease.explained (i : FlatIncrease) : Guard := .all [
  premise explanationSource "Die Erklärung bezeichnet den konkreten Umlagegrund" i.statesTheCostGround,
  premise explanationSource "Sie erläutert den Grund der Umlage für diese Betriebskostenposition" i.explainsTheConcreteReallocationGround]

def FlatIncrease.applies (i : FlatIncrease) (s : Scope) : Guard := .all [
  i.change.bound i.charge s flatIncreaseSource,i.charge.economy,
  .check "Die Pauschalenerhöhung erklärt der Vermieter" (i.statement.side == .landlord),
  i.statement.delivered i.charge.agreement.lease i.change.id s flatIncreaseSource, i.statement.textForm, i.explained,
  premise flatIncreaseSource "Der Mietvertrag lässt die Umlage im geprüften Umfang gerade für diese Pauschale zu"
    i.permittedByContractForThisExtent,
  whenKnown i.change.decided flatIncreaseSource "Festsetzung der konkreten Betriebskostenänderung" fun costs =>
    i.statement.withIssue s flatIncreaseSource fun issued =>
      .check "Die konkret bezifferte Kostensteigerung war bei Abgabe rechtlich festgestellt" (costs.noLaterThan issued),
  i.change.withShares flatIncreaseSource fun former after =>
    i.increaseMonthlyCents.checked "Bezeichneter monatlicher Umlagebetrag" [flatIncreaseSource] fun requested =>
      .check "Der positive Umlagebetrag übersteigt den auf den Mieter entfallenden Mehrbetrag nicht"
        (former < after && 0 < requested && requested ≤ after - former)]

def firstForwardDay (received : Date) : Date := (closeOfFollowingMonth received 1).lastDay.addDays 1

def FlatIncrease.forward (i : FlatIncrease) (s : Scope) (read : Date → Guard) : Guard := .all [
  i.applies s,
  whenKnown i.statement.received ordinaryDateSource "Zugangstag der Erhöhungserklärung" fun receipt =>
    let start := firstForwardDay receipt.day
    i.change.operativeDay.checked "Tatsächlicher Ausgangstag der erhöhten Kosten" [ordinaryDateSource] fun effective => .all [
      .check "Die Betriebskostenerhöhung gilt spätestens ab dem berechneten ersten Zahlungstag" (onOrBefore effective start),
      s.during (.occurred ⟨start,0⟩) ordinaryDateSource,read start]]

def FlatIncrease.startDay (i : FlatIncrease) (s : Scope) : Option Date := do
  let receipt ← i.statement.received.when?
  if (i.forward s (fun _ => .top)).established then some (firstForwardDay receipt.day) else none

structure RetroactiveCosts where
  declaration : String
  change : String
  startsOn : Datum Date := .unknown
  legallyRetroactiveIncrease : Evidence := .unknown
  learned : Observation := .unknown
  knewThisConcreteIncrease : Evidence := .unknown
  threeMonthCalendar : CalendarPolicy := .unknown
  monthlyRetroPortionCents : Datum Nat := .unknown
  belongsToTheRetroactivePart : Evidence := .unknown
  yearOfLegalReceiptGovernsPriorYear : Evidence := .unknown
  deriving Repr

def RetroactiveCosts.knowledgePeriod (r : RetroactiveCosts) (i : FlatIncrease) (s : Scope) : Guard := .all [
  if r.declaration == i.statement.id && r.change == i.change.id then .top
  else missing knowledgeSource "Kenntnis betrifft die konkret zur Rückwirkung geltend gemachte Betriebskostenänderung",
  r.learned.seen s.atTime "Vermieter erlangte nachgewiesene Kenntnis" [knowledgeSource],
  premise knowledgeSource "Die Kenntnis betrifft die bereits festgesetzte konkrete Erhöhung, etwa aus dem einschlägigen Gebührenbescheid"
    r.knewThisConcreteIncrease,
  whenKnown r.learned knowledgeSource "Tag der Kenntnis von der konkreten Erhöhung" fun learned =>
    i.statement.withIssue s knowledgeSource fun issued =>
      whenKnown i.change.decided knowledgeSource "Festsetzung der konkret nachträglichen Kostenerhöhung" fun cost => .all [
        .check "Festsetzung, Kenntnis und Abgabe folgen in dieser Reihenfolge"
          (cost.noLaterThan learned && learned.noLaterThan issued),
        (match (Deadlines.periodEnd learned.day .event (.months 3)).toOption with
         | some ending => (DeadlineWindow.mk ending r.threeMonthCalendar).timely issued knowledgeSource
         | none => missing knowledgeSource "Kalendarische Grenze von drei Monaten nach Kenntnis")]]

def priorYearStart (day : Date) : Date := Std.Time.PlainDate.ofYearMonthDayClip (day.year - 1) 1 1

private def retroStart (costsFrom declarationDay : Date) : Date :=
  let floor := priorYearStart declarationDay
  if before costsFrom floor then floor else costsFrom

def RetroactiveCosts.withFirstDay (r : RetroactiveCosts) (i : FlatIncrease) (s : Scope) (read : Date → Guard) : Guard := .all [
  i.applies s,
  if r.declaration == i.statement.id && r.change == i.change.id then .top
  else missing retroSource "Rückwirkung betrifft dieselbe Kostenänderung und Erhöhungserklärung",
  premise retroSource "Die konkreten Betriebskosten wurden für einen zurückliegenden Zeitraum rechtlich erhöht" r.legallyRetroactiveIncrease,
  premise retroSource "Der beurteilte Teil der Umlage folgt rechtlich aus dieser konkreten rückwirkenden Erhöhung" r.belongsToTheRetroactivePart,
  premise retroSource "Das Kalenderjahr des wirksamen Zugangs ist im geprüften Fall für die Vorjahresgrenze maßgeblich"
    r.yearOfLegalReceiptGovernsPriorYear,
  r.monthlyRetroPortionCents.checked "Monatlicher auf die rückwirkende Teilerhöhung entfallender Betrag" [retroSource] fun back =>
    i.increaseMonthlyCents.checked "Monatlicher Umlagebetrag insgesamt" [retroSource] fun whole =>
      .check "Der rückwirkende Anteil ist positiv und übersteigt die konkrete Erhöhung nicht" (0 < back && back ≤ whole),
  r.knowledgePeriod i s,
  r.startsOn.checked "Tag, ab dem die Betriebskosten rückwirkend erhöht wurden" [retroSource] fun begins =>
    whenKnown i.change.decided retroSource "Bezeichneter Zeitpunkt der nachträglichen Festsetzung" fun decided =>
      whenKnown i.statement.received retroSource "Maßgeblicher Zugang der wirksamen Erhöhungserklärung" fun receipt =>
        i.change.operativeDay.checked "Erster Geltungstag der konkreten erhöhten Betriebskosten" [retroSource] fun effective =>
          let start := retroStart begins receipt.day
          .all [.check "Der Kostenmehrbetrag gilt bereits für eine Zeit vor seiner Festsetzung" (before begins decided.day),
            .check "Der rückwirkende Anfangstag gehört zu derselben Kostensteigerung" (begins == effective),
            s.during (.occurred ⟨start,0⟩) retroSource,read start]]

def RetroactiveCosts.firstDay (r : RetroactiveCosts) (i : FlatIncrease) (s : Scope) : Option Date := do
  let day ← r.startsOn.value?
  let receipt ← i.statement.received.when?
  if (r.withFirstDay i s (fun _ => .top)).established then some (retroStart day receipt.day) else none

structure FlatReduction where
  charge : ChargeScope
  change : MonthlyChange
  reducedOn : Observation := .unknown
  formerFlatRateCents : Datum Nat := .unknown
  dateIsWhenCostsFell : Evidence := .unknown
  deriving Repr

def FlatReduction.withAmount (r : FlatReduction) (s : Scope) (read : Nat → Guard) : Guard := .all [
  r.change.bound r.charge s lowerFlatSource,
  r.reducedOn.seen s.atTime "Zeitpunkt der tatsächlichen Ermäßigung dieser Betriebskosten" [lowerFlatSource],
  s.during r.reducedOn lowerFlatSource,
  premise lowerFlatSource "Die konkret geprüfte Kostenposition ist seit diesem Zeitpunkt rechtlich ermäßigt"
    r.dateIsWhenCostsFell,
  r.change.operativeDay.checked "Geltungstag der konkret bezifferten ermäßigten Betriebskosten" [lowerFlatSource] fun day =>
    whenKnown r.reducedOn lowerFlatSource "Rechtlich festgelegter Beginn der Ermäßigung" fun reduced =>
      .check "Bezifferter Kostenbefund und Kürzung der Pauschale betreffen denselben Beginn" (reduced.day == day),
  r.change.withShares lowerFlatSource fun former after =>
    r.formerFlatRateCents.checked "Bisherige Pauschale für die rechtlich zugeordneten Betriebskosten" [lowerFlatSource] fun old =>
      .all [.check "Der rechtlich maßgebliche Anteil ist gesunken und lässt sich aus der Pauschale abziehen"
        (after < former && former - after ≤ old),read (old - (former - after))]]

structure ReductionNotice where
  statement : Communication
  informsOfThisExactReduction : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  deriving Repr

def ReductionNotice.performed (n : ReductionNotice) (r : FlatReduction) (s : Scope) : Guard := .all [
  r.withAmount s (fun _ => .top),
  .check "Die Ermäßigung wird vom Vermieter dem Mieter mitgeteilt" (n.statement.side == .landlord),
  n.statement.delivered r.charge.agreement.lease r.change.id s lowerNoticeSource,
  premise lowerNoticeSource "Die zugegangene Mitteilung erfasst die konkrete Ermäßigung" n.informsOfThisExactReduction,
  premise lowerNoticeSource "Die Mitteilung erfolgte unverzüglich" n.legallyPrompt,
  whenKnown r.reducedOn lowerNoticeSource "Eingetretene Ermäßigung" fun reduced =>
    whenKnown n.statement.received lowerNoticeSource "Zugang der Mitteilung über die Ermäßigung" fun told =>
      .check "Zugang der konkreten Mitteilung liegt seit der Ermäßigung" (reduced.noLaterThan told)]

structure AdvanceAdjustment where
  charge : ChargeScope
  accounting : AccountingPeriod
  deliveredBill : BillDelivery
  statement : Communication
  formerMonthlyCents : Datum Nat := .unknown
  adjustedMonthlyCents : Datum Nat := .unknown
  sameAdvanceAndComponent : Evidence := .unknown
  assessedBillIsBasisForThisAdjustment : Evidence := .unknown
  adjustedLevelLegallyReasonable : Evidence := .unknown
  deriving Repr

def AdvanceAdjustment.applies (a : AdvanceAdjustment) (s : Scope) : Guard := .all [
  a.charge.bound s advancesSource, a.charge.economy, a.charge.agreement.advances advancesSource,
  premise advancesSource "Diese Betriebskostenvorauszahlungen sind im einschlägigen Vertragsmodus wirksam vereinbart"
    a.charge.agreement.permittedUnderOtherProvisions,
  a.statement.delivered a.charge.agreement.lease a.deliveredBill.id s advancesSource,a.statement.textForm,
  premise advancesSource "Erklärung, Abrechnung und Vorauszahlung betreffen dieselbe Betriebskostenkomponente"
    a.sameAdvanceAndComponent,
  premise advancesSource "Die vorgelegte Abrechnung trägt materiell die Anpassung der betreffenden Vorauszahlung"
    a.assessedBillIsBasisForThisAdjustment,
  premise advancesSource "Die künftig bestimmte Vorauszahlung ist in dieser Höhe angemessen" a.adjustedLevelLegallyReasonable,
  a.statement.withIssue s advancesSource fun issued =>
    match s.atTime.tick?,issued.tick? with
    | some reviewed,some atTime => .all [
        a.accounting.scope s.lease a.charge.agreement reviewed advancesSource,
        a.deliveredBill.applies a.accounting reviewed advancesSource,
        .check "Die Abrechnung wurde vor oder bei Abgabe der Anpassung mitgeteilt" (a.deliveredBill.delivered.event.atTime ≤ atTime)]
    | _,_ => missing advancesSource "Zeitliche Reihenfolge von einschlägiger Abrechnung und Anpassungserklärung",
  a.formerMonthlyCents.checked "Vorherige monatliche Vorauszahlung für dieselbe Kostenposition" [advancesSource] fun prior =>
    a.adjustedMonthlyCents.checked "Künftig festgesetzte angemessene Vorauszahlung" [advancesSource] fun changed =>
      .check "Die Erklärung bestimmt eine geänderte monatliche Vorauszahlung" (prior != changed)]

def economicReview (c : ChargeScope) (s : Scope) : Branch String :=
  issue "560-cost-change-observes-economic-efficiency" [economySource] c.operatingCost.cost.id
    "Die konkret geprüfte Veränderung der Betriebskosten entspricht dem Grundsatz der Wirtschaftlichkeit."
    (.all [c.bound s economySource,c.economy]) s.atTime.tick?

def FlatIncrease.findings (i : FlatIncrease) (s : Scope) (retro : Option RetroactiveCosts := none) : List (Branch String) :=
  let subject := i.charge.agreement.lease.subject ++ " · " ++ i.statement.id
  let receipt := i.statement.received.when?.bind Moment.tick?
  [issue "560-landlord-may-pass-through-flat-rate-cost-rise" [flatIncreaseSource] subject
    "Der Vermieter kann den bezeichneten Anteil der Betriebskostensteigerung durch die geprüfte Erklärung auf den Mieter umlegen."
    (i.applies s) receipt,
   issue "560-increase-states-and-explains-its-ground" [explanationSource] subject
     "Die konkrete Erklärung bezeichnet den Umlagegrund und erläutert ihn."
     (.all [i.statement.delivered i.charge.agreement.lease i.change.id s explanationSource,i.explained]) receipt,
   issue "560-ordinary-forward-date" [ordinaryDateSource] subject
    (match i.startDay s with
     | some day => s!"Die erhöhte Betriebskostenpauschale ist im bezeichneten Umfang regulär ab {dateText day} geschuldet."
     | none => "Regulär ist der bezeichnete Mehrbetrag mit Beginn des übernächsten Monats nach Zugang der Erklärung geschuldet.")
    (i.forward s (fun _ => .top)) (i.startDay s |>.bind (fun day => (Moment.mk day 0).tick?)),
   economicReview i.charge s] ++
  match retro with
  | some r => [
    issue "560-issued-within-three-months-of-knowledge" [knowledgeSource] subject
      "Der Vermieter hat die konkret bezeichnete Erklärung innerhalb von drei Monaten nach Kenntnis der Erhöhung abgegeben."
      (r.knowledgePeriod i s) (i.statement.made.when?.bind Moment.tick?),
    issue "560-partly-effective-retrospectively-with-prior-year-limit" [retroSource,knowledgeSource] subject
      (match r.firstDay i s,r.monthlyRetroPortionCents.value? with
       | some start,some portion => s!"Die Erhöhung wirkt im zugeordneten Umfang von {portion} Cent monatlich ab {dateText start} zurück."
       | _,_ => "Die Rückwirkung ist auf den belegten Anteil und frühestens den Beginn des vorhergehenden Kalenderjahrs begrenzt.")
      (r.withFirstDay i s (fun _ => .top)) (r.firstDay i s |>.bind (fun day => (Moment.mk day 0).tick?))]
  | none => []

def FlatReduction.amount (r : FlatReduction) (s : Scope) : Option Nat := do
  let old ← r.formerFlatRateCents.value?
  let former ← r.change.formerTenantShareCents.value?
  let current ← r.change.changedTenantShareCents.value?
  if (r.withAmount s (fun _ => .top)).established then some (old - (former - current)) else none

def FlatReduction.findings (r : FlatReduction) (s : Scope) (notice : Option ReductionNotice := none) : List (Branch String) :=
  let subject := r.charge.agreement.lease.subject ++ " · " ++ r.change.id
  let start := r.reducedOn.when?.bind Moment.tick?
  [issue "560-reduced-flat-rate-from-time-costs-fell" [lowerFlatSource] subject
    (match r.amount s with
     | some amount => s!"Seit der Ermäßigung beträgt die Betriebskostenpauschale {amount} Cent monatlich."
     | none => "Die Pauschale ist ab der festgestellten Ermäßigung entsprechend herabzusetzen.")
    (r.withAmount s (fun _ => .top)) start,
   issue "560-tenant-must-be-informed-of-cost-reduction" [lowerNoticeSource] subject
    "Der Vermieter hat die eingetretene Betriebskostenermäßigung dem Mieter unverzüglich mitzuteilen."
    (r.withAmount s (fun _ => .top)) start,
   economicReview r.charge s] ++
  match notice with
  | some report => [issue "560-prompt-reduction-notice-performed" [lowerNoticeSource] subject
      "Die konkrete Ermäßigung wurde dem Mieter unverzüglich mitgeteilt."
      (report.performed r s) (report.statement.received.when?.bind Moment.tick?)]
  | none => []

def AdvanceAdjustment.findings (a : AdvanceAdjustment) (s : Scope) : List (Branch String) :=
  let subject := a.charge.agreement.lease.subject ++ " · " ++ a.statement.id
  [issue "560-either-party-can-adjust-advance-after-bill" [advancesSource] subject
    (match a.adjustedMonthlyCents.value? with
     | some amount => s!"Die erklärende Partei passt die Vorauszahlung nach der Abrechnung auf {amount} Cent monatlich an."
     | none => "Nach der Abrechnung kann die erklärende Partei die Vorauszahlung auf eine angemessene Höhe anpassen.")
    (a.applies s) (a.statement.received.when?.bind Moment.tick?),
   economicReview a.charge s]

def protection (c : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "560-adverse-agreement-ineffective" [protectionSource] (c.agreement.lease.subject ++ " · " ++ c.agreement.id)
    "Die zum Nachteil des Mieters abweichende Abrede ist im geprüften Umfang unwirksam."
    (.all [(IncreaseBasis.operatingCosts560).appliesInScope s,c.ineffectiveUnder s protectionSource]) s.atTime.tick?

namespace Examples

open Std.Time

set_option maxHeartbeats 12000000
set_option maxRecDepth 13000

private def point (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip y m d,0⟩
private def stamp (t : Moment) : Tick := t.tick?.getD 0
private def key : LeaseRef := ⟨"Mietvertrag F81","Wohnung 2, Rosenweg","Ronja","Minh"⟩
private def granted := point 2024 1 1
private def evaluation := point 2028 5 15
private def lease : LeaseObligationsAndRentReduction.LeaseContext := ⟨key,
  ⟨"Mietvertrag F81",stamp granted,.yes⟩,⟨stamp granted,none,stamp (point 2029 1 1),.yes⟩,
  stamp (point 2029 1 1),.residential,.yes,.yes,.yes⟩
private def scope : Scope := ⟨⟨lease,stamp evaluation,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,
  evaluation,.expresslyExcluded⟩
private def costs : OperatingCostReview := ⟨⟨key,"Gebühren für laufende Abfallentsorgung"⟩,
  stamp evaluation,.propertyRight key.landlord .yes,.yes,.yes⟩
private def flat : BillingAgreement := ⟨key,"Pauschale U91",stamp granted,.flatRate,.yes,.yes,.unknown,.unknown⟩
private def flatScope : ChargeScope := ⟨flat,costs,.yes,.yes⟩
private def text : Form.DeclarationFacts := {
  readable := .yes
  declarantNamed := .yes
  declarationOnMedium := .yes
  personallyAddressed := .yes
  sufficientlyAccessibleRetention := .yes
  unchangedReproduction := .yes}
private def inform (id change : String) (side : Side) (issued received : Moment) : Communication :=
  let (actor,addressee) := if side == .landlord then (key.landlord,key.tenant) else (key.tenant,key.landlord)
  ⟨key,change,id,side,actor,addressee,.occurred issued,.occurred received,
    some (.assessed ⟨id,addressee,⟨stamp issued,stamp received,.yes,.yes⟩,.yes⟩),text⟩
private def decided := point 2027 9 20
private def firstCostDay := (point 2025 7 1).day
private def chargeIncrease : MonthlyChange := ⟨"Nachtrag Gebühren N81",flat.id,costs.cost.id,.occurred decided,
  .found firstCostDay,.found 10000,.found 11800,.yes,.yes⟩
private def flatNotice := inform "Pauschalenerhöhung E81" chargeIncrease.id .landlord (point 2027 12 30) (point 2027 12 31)
private def increase : FlatIncrease := ⟨flatScope,chargeIncrease,flatNotice,.found 1600,.yes,.yes,.yes⟩
private def retro : RetroactiveCosts := ⟨flatNotice.id,chargeIncrease.id,.found firstCostDay,.yes,.occurred (point 2027 9 30),
  .yes,.unadjusted .yes,.found 1400,.yes,.yes⟩
private def afterDeadline : FlatIncrease := {increase with
  statement := inform flatNotice.id chargeIncrease.id .landlord (point 2027 12 31) (point 2027 12 31)}
private def conflictingIssue : FlatIncrease := {increase with
  statement := {flatNotice with access := afterDeadline.statement.access}}
private def reduced := point 2027 6 1
private def reductionChange : MonthlyChange := ⟨"Gebührenentlastung G37",flat.id,costs.cost.id,.occurred reduced,
  .found reduced.day,.found 10000,.found 9500,.yes,.yes⟩
private def decrease : FlatReduction := ⟨flatScope,reductionChange,.occurred reduced,.found 12000,.yes⟩
private def reductionNotice : ReductionNotice := ⟨inform "Mitteilung W19" reductionChange.id .landlord (point 2027 6 2) (point 2027 6 3),.yes,.yes⟩
private def uneconomicReduction : FlatReduction :=
  {decrease with charge := {flatScope with economicallyEfficientForThisChange := .no}}
private def advance : BillingAgreement := ⟨key,"Vorauszahlung A18",stamp granted,.advance,.yes,.yes,.found 12000,.yes⟩
private def advanceScope : ChargeScope := {flatScope with agreement := advance}
private def account : AccountingPeriod := ⟨⟨key,advance.id,"Abrechnungsjahr 2027"⟩,(point 2027 1 1).day,(point 2027 12 31).day,.yes,.yes⟩
private def billAt := point 2028 3 20
private def bill : BillDelivery := ⟨account.ref,"Abrechnung R85",key.landlord,key.tenant,
  ⟨⟨"Zugang der Abrechnung",stamp billAt,.yes⟩,billAt⟩,.yes,[],.yes⟩
private def adjustment : AdvanceAdjustment := ⟨advanceScope,account,bill,
  inform "Anpassung Z28" bill.id .tenant (point 2028 3 23) (point 2028 3 25),.found 12000,.found 11500,.yes,.yes,.yes⟩
private def waived : ProtectedRentClause := ⟨⟨key,"Ausschluss der Pauschalensenkung",key.landlord,key.tenant,
  "Betriebskostenpauschale",.occurred (point 2026 6 1),.yes⟩,.yes⟩
private def openResult (g : Guard) : Bool := !g.established && !g.established false

theorem contractual_flat_rate_actual_cost_and_explanation_control_forward_increase :
    let missingCopy := {increase with statement := {flatNotice with access := none}}
    let formMissing := {increase with statement := {flatNotice with text := {text with readable := .no}}}
    (increase.applies scope).established ∧ increase.startDay scope = some (point 2028 2 1).day ∧
    ({increase with permittedByContractForThisExtent := .no}.applies scope).established false ∧
    ({increase with explainsTheConcreteReallocationGround := .no}.applies scope).established false ∧
    ({increase with increaseMonthlyCents := .found 1801}.applies scope).established false ∧
    (formMissing.applies scope).established false ∧ openResult (missingCopy.applies scope) ∧
    ({increase with charge := advanceScope}.applies scope).established false ∧
    ({increase with charge := {flatScope with economicallyEfficientForThisChange := .no}}.applies scope).established false := by decide

theorem three_months_use_knowledge_and_dispatch_but_normal_effect_uses_receipt :
    let wrongRetroStart := {retro with startsOn := .found (point 2027 1 5).day}
    let noKnowledge := {retro with knewThisConcreteIncrease := .no}
    let nextYear := {increase with statement := inform flatNotice.id chargeIncrease.id .landlord (point 2027 12 30) (point 2028 1 2)}
    (retro.knowledgePeriod increase scope).established ∧
    retro.firstDay increase scope = some (point 2026 1 1).day ∧
    (retro.knowledgePeriod afterDeadline scope).established false ∧
    retro.firstDay afterDeadline scope = none ∧ afterDeadline.startDay scope = some (point 2028 2 1).day ∧
    wrongRetroStart.firstDay increase scope = none ∧ noKnowledge.firstDay increase scope = none ∧
    retro.firstDay nextYear scope = some (point 2027 1 1).day ∧ nextYear.startDay scope = some (point 2028 3 1).day := by decide

theorem inconsistent_issue_times_leave_dispatch_and_change_open :
    let reverse := {afterDeadline with statement := {afterDeadline.statement with access := flatNotice.access}}
    openResult (retro.knowledgePeriod conflictingIssue scope) ∧
    openResult (retro.knowledgePeriod reverse scope) ∧
    openResult (conflictingIssue.applies scope) ∧
    retro.firstDay conflictingIssue scope = none ∧ conflictingIssue.startDay scope = none := by decide

theorem decrease_applies_as_of_cost_change_and_prompt_notice_is_separate :
    decrease.amount scope = some 11500 ∧
    (reductionNotice.performed decrease scope).established ∧
    ({reductionNotice with legallyPrompt := .no}.performed decrease scope).established false ∧
    ({decrease with reducedOn := .occurred (point 2027 6 2)}.withAmount scope (fun _ => .top)).established false ∧
    (decrease.findings scope).all (·.supported) := by decide

theorem reduction_and_notice_survive_a_separately_refuted_efficiency_assessment :
    uneconomicReduction.amount scope = some 11500 ∧
    (reductionNotice.performed uneconomicReduction scope).established ∧
    (uneconomicReduction.findings scope (some reductionNotice)).countP (·.supported) = 3 ∧
    (economicReview uneconomicReduction.charge scope).guard.established false := by decide

theorem both_advance_parties_need_a_prior_account_and_reasonable_new_amount :
    let byLandlord := {adjustment with statement := inform "Anpassung V27" bill.id .landlord (point 2028 3 23) (point 2028 3 24)}
    let tooEarly := {adjustment with statement := inform "Erklärung zu früh" bill.id .tenant (point 2028 3 19) (point 2028 3 21)}
    (adjustment.applies scope).established ∧ (byLandlord.applies scope).established ∧
    (tooEarly.applies scope).established false ∧
    ({adjustment with adjustedLevelLegallyReasonable := .no}.applies scope).established false ∧
    ({adjustment with assessedBillIsBasisForThisAdjustment := .no}.applies scope).established false ∧
    (protection waived scope).supported := by decide

private def demo (id summary : String) (findings : List (Branch String)) : PackageCase :=
  ⟨"OCC-" ++ id,summary,findings,evaluation.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "560-PAUSCHALE-ANTEILIGE-UMLAGE" "Der Mietvertrag erlaubt die anteilige Umlage der konkret bezifferten und begründeten Gebührensteigerung."
    (increase.findings scope),
  demo "560-VERTRAGSBEFUGNIS-FEHLT" "Die Betriebskostenpauschale ist vereinbart. Die Umlage erhöhter Betriebskosten ist vertraglich ausgeschlossen."
    ({increase with permittedByContractForThisExtent := .no}.findings scope),
  demo "560-UMLAGEGRUND-OHNE-ERLAEUTERUNG" "Der Vermieter bezeichnet die Gebührensteigerung. Die Erklärung enthält keine Erläuterung für die Umlage."
    ({increase with explainsTheConcreteReallocationGround := .no}.findings scope),
  demo "560-RUECKWIRKUNG-VORJAHR" "Der Gebührenbescheid setzt die Kosten rückwirkend ab Juli 2025 fest. Die Erhöhungserklärung wird fristgerecht abgegeben und geht im Dezember 2027 zu."
    (increase.findings scope (some retro)),
  demo "560-RUECKWIRKUNG-ABGABE-ZU-SPAET" "Der Vermieter gibt die Erklärung einen Tag nach Ablauf der drei Monate seit Kenntnis ab."
    (afterDeadline.findings scope (some retro)),
  demo "560-WIDERSPRUECHLICHE-ABGABE" "Die Fallakte und der zugeordnete Zugangsbeleg nennen für dieselbe Erklärung unterschiedliche Abgabetage."
    (conflictingIssue.findings scope (some retro)),
  demo "560-SENKUNG-AB-KOSTENWEGFALL" "Die Kosten sinken mit dem bezeichneten Tag. Die Senkung und die Pflicht zur Mitteilung stehen fest."
    (decrease.findings scope),
  demo "560-ERMAESSIGUNG-UNVERZUEGLICH-MITGETEILT" "Der Vermieter hat die tatsächliche Senkung im rechtlich als unverzüglich beurteilten Zeitraum mitgeteilt."
    (decrease.findings scope (some reductionNotice)),
  demo "560-SENKUNG-BEI-WIRTSCHAFTLICHKEITSVERSTOSS" "Die Betriebskosten sinken. Der Vermieter teilt dies rechtzeitig mit. Ein gesonderter Befund ergibt einen Verstoß gegen die Wirtschaftlichkeit."
    (uneconomicReduction.findings scope (some reductionNotice)),
  demo "560-MIETER-PASST-VORAUSZAHLUNG-AN" "Auf Grundlage der konkret zugeordneten Abrechnung mindert der Mieter die Vorauszahlung auf den als angemessen geprüften Betrag."
    (adjustment.findings scope),
  demo "560-VORAUSZAHLUNG-RECHTSGRUND-OFFEN" "Die Abrechnung ist mitgeteilt. Ihre Eignung als Grundlage der konkret geltend gemachten Anpassung ist ungeklärt."
    ({adjustment with assessedBillIsBasisForThisAdjustment := .unknown}.findings scope),
  demo "560-WIRTSCHAFTLICHKEIT-FEHLT" "Die geltend gemachte Veränderung verletzt nach dem geprüften Befund den Grundsatz der Wirtschaftlichkeit."
    ({increase with charge := {flatScope with economicallyEfficientForThisChange := .no}}.findings scope),
  demo "560-VERTRAGLICHER-AUSSCHLUSS-DER-SENKUNG" "Die Klausel benachteiligt den Mieter durch den Ausschluss der betriebsbedingten Pauschalensenkung."
    [protection waived scope]]

end Examples

def package : Package := ⟨"operating-cost-changes", "Veränderungen von Betriebskosten § 560 BGB", Examples.cases⟩

end GermanLegalLean.BGB.OperatingCostChanges
