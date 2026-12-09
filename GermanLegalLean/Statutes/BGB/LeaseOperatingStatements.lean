import GermanLegalLean.Statutes.BGB.LeaseOperatingCosts
import GermanLegalLean.Statutes.BGB.LeaseTermEndAndRenewal

namespace GermanLegalLean.BGB.LeaseOperatingStatements

open LeaseOperatingCosts (fact gap emit observed residentialContract incompatibleEvidence BillingAgreement)
open LeaseObligationsAndRentReduction (LeaseRef LeaseContext)
open LeaseTermEndAndRenewal (CivilOccurrence computedCutoff startOfDayTick)
open Obligations (Datum)
open PerformanceBreach (Occurrence)

abbrev yearlySource := "bgb.556.3.1.annual-accounting-for-advances"
abbrev economicalSource := "bgb.556.3.1.accounting-observes-economic-efficiency"
abbrev notifySource := "bgb.556.3.2.notice-within-twelve-months-of-period-end"
abbrev landlordExclusionSource := "bgb.556.3.3.late-landlord-additional-claim-excluded"
abbrev landlordExcuseSource := "bgb.556.3.3.landlord-exception-for-delay-without-responsibility"
abbrev partialSource := "bgb.556.3.4.no-duty-to-render-partial-statements"
abbrev tenantDeadlineSource := "bgb.556.3.5.tenant-objection-within-twelve-months-of-receipt"
abbrev tenantExclusionSource := "bgb.556.3.6.late-tenant-objections-excluded"
abbrev tenantExcuseSource := "bgb.556.3.6.tenant-exception-for-delay-without-responsibility"
abbrev inspectionSource := "bgb.556.4.1.tenant-may-inspect-underlying-records-on-request"
abbrev electronicSource := "bgb.556.4.2.landlord-may-provide-those-records-electronically"

private def dated (e : CivilOccurrence) (time : Tick) (src label : String) : Guard :=
  match e.event.established with
  | .yes => e.verifiedThrough time src label
  | x => fact src label x

structure AccountingRef where
  lease : LeaseRef
  agreement : String
  period : String
  deriving Repr, BEq

def AccountingRef.label (r : AccountingRef) : String := r.lease.subject ++ " · " ++ r.period

structure AccountingPeriod where
  ref : AccountingRef
  identifiedFirstDay : Deadlines.Date
  lastIncludedDay : Deadlines.Date
  legallyDeterminedPeriodForThisAdvance : Evidence := .unknown
  economicalAccounting : Evidence := .unknown
  deriving Repr

def AccountingPeriod.scope (p : AccountingPeriod) (l : LeaseContext) (a : BillingAgreement) (t : Tick)
    (src : String) : Guard :=
  if p.ref.lease != l.key || p.ref.agreement != a.id || p.ref.period.isEmpty then
    gap src "Betriebskostenabrechnung für genau den bezeichneten Zeitraum und die vereinbarten Vorauszahlungen"
  else .all [a.context l t src,a.advances src,
    .check "Erster und letzter ganzer Kalendertag des Abrechnungszeitraums sind geordnet"
      (compare p.identifiedFirstDay p.lastIncludedDay != .gt),
    fact src "Der Zeitraum und seine Grenzen sind für genau diese Betriebskostenvorauszahlungen rechtlich bestimmt"
      p.legallyDeterminedPeriodForThisAdvance]

structure AccountingCalendar where
  place : String
  legallyProperPlaceUnderSection193 : Evidence := .unknown
  holidays : Deadlines.Holidays := []
  deriving Repr

def AccountingCalendar.firstLateDay (c : AccountingCalendar) (origin : Deadlines.Date) : Option Tick :=
  if c.place.isEmpty || c.legallyProperPlaceUnderSection193 != .yes then none
  else computedCutoff origin (.months 12) (.declaration (some c.place)) c.holidays

private def deadline (time : Option Tick) (src label : String) (accept : Tick → Guard) : Guard :=
  match time with
  | some t => accept t
  | none => gap src label

def AccountingPeriod.landlordDeadline (p : AccountingPeriod) (cal : AccountingCalendar) : Option Tick :=
  if p.legallyDeterminedPeriodForThisAdvance == .yes then cal.firstLateDay p.lastIncludedDay else none

def AccountingPeriod.closedAt (p : AccountingPeriod) : Option Tick :=
  if p.legallyDeterminedPeriodForThisAdvance == .yes then startOfDayTick (p.lastIncludedDay.addDays 1) else none

structure ChargeDemandRef where
  ref : AccountingRef
  id : String
  deriving Repr, BEq

structure StatementCoverage where
  demand : ChargeDemandRef
  accountedCents : Datum Nat := .unknown
  legallyAccountedForByThisStatement : Evidence := .unknown
  deriving Repr

def StatementCoverage.conflictsWith (first second : StatementCoverage) : Bool :=
  first.demand == second.demand &&
    (first.legallyAccountedForByThisStatement == .disputed || second.legallyAccountedForByThisStatement == .disputed ||
      incompatibleEvidence first.legallyAccountedForByThisStatement second.legallyAccountedForByThisStatement ||
      (first.legallyAccountedForByThisStatement == .yes && second.legallyAccountedForByThisStatement == .yes &&
        (match first.accountedCents,second.accountedCents with
         | .found a,.found b => a != b
         | .disputed,_ | _,.disputed => true
         | _,_ => false)))

structure BillDelivery where
  ref : AccountingRef
  id : String
  sender : String
  recipient : String
  delivered : CivilOccurrence
  legalNotificationForThisPeriod : Evidence := .unknown
  statedAdditionalClaims : List StatementCoverage := []
  statementCoverageComprehensivelyAssessed : Evidence := .unknown
  deriving Repr

def BillDelivery.applies (b : BillDelivery) (p : AccountingPeriod) (reviewedAt : Tick) (src : String) : Guard :=
  if b.ref != p.ref || b.id.isEmpty || b.sender != p.ref.lease.landlord || b.recipient != p.ref.lease.tenant then
    gap src "Rechtlich einschlägige Abrechnung vom Vermieter an den Mieter für diesen Zeitraum"
  else .all [dated b.delivered reviewedAt src "Rechtlich einschlägige Abrechnung ist dem Mieter mitgeteilt worden",
    (if b.delivered.event.established == .yes then
      deadline p.closedAt src "Ende des Zeitraums vor Mitteilung seiner abschließenden Abrechnung" fun boundary =>
        .check "Die abschließende Abrechnung wurde nach Ende des Abrechnungszeitraums mitgeteilt"
          (boundary ≤ b.delivered.event.atTime)
    else .top),
    fact src "Mitteilung ist nach der maßgeblichen Prüfung formell hinreichend und betrifft genau diesen Zeitraum"
      b.legalNotificationForThisPeriod]

def BillDelivery.timely (b : BillDelivery) (p : AccountingPeriod) (cal : AccountingCalendar) (t : Tick) : Guard :=
  let src := notifySource
  .all [b.applies p t src,
    if b.delivered.event.established == .yes then
      deadline (p.landlordDeadline cal) src "Fristende für die Mitteilung aus dem Ende des Abrechnungszeitraums" fun cutoff =>
        .check "Der Zugang liegt vor der ersten Zeitmarke nach dem kalendarischen Fristende"
          (b.delivered.event.atTime < cutoff)
    else .top]

def BillDelivery.coverageConflicts (b other : BillDelivery) (demand : ChargeDemandRef) : Bool :=
  !b.id.isEmpty && b.id == other.id && b.ref == other.ref &&
    b.statedAdditionalClaims.any (fun first => first.demand == demand &&
      other.statedAdditionalClaims.any (first.conflictsWith ·))

def BillDelivery.receiptConflicts (b other : BillDelivery) : Bool :=
  !b.id.isEmpty && b.id == other.id && b.ref == other.ref && b.sender == other.sender && b.recipient == other.recipient &&
    !b.delivered.event.name.isEmpty && b.delivered.event.name == other.delivered.event.name &&
    (incompatibleEvidence b.delivered.event.established other.delivered.event.established ||
      incompatibleEvidence b.legalNotificationForThisPeriod other.legalNotificationForThisPeriod ||
      (b.delivered.event.established == .yes && other.delivered.event.established == .yes &&
        b.delivered.event.atTime != other.delivered.event.atTime))

def BillDelivery.includes (b : BillDelivery) (r : ChargeDemandRef) (amount : Nat) : Guard :=
  let src := landlordExclusionSource
  let matching := b.statedAdditionalClaims.filter (·.demand == r)
  if b.coverageConflicts b r then fact src "Betrag oder Deckung desselben Forderungsteils in derselben Abrechnung ist widersprüchlich belegt" .disputed
  else .any ((matching.map fun c => .all [
      fact src "Diese Abrechnung rechnet denselben konkret geltend gemachten Nachforderungsbestandteil ab"
        c.legallyAccountedForByThisStatement,
      c.accountedCents.checked "In dieser Abrechnung rechtlich erfasste Nachforderung" [src] fun cents =>
        .check "Der nun verlangte Betrag ist von dem rechtzeitig abgerechneten Betrag gedeckt" (amount ≤ cents)]) ++
    [fact src "Eine weitere rechtzeitige Abrechnungsposition für diese Nachforderung ist möglich"
      (absentEvidence b.statementCoverageComprehensivelyAssessed)])

def BillDelivery.knownAccountedAmount (b : BillDelivery) (r : ChargeDemandRef) : Option Nat := do
  if b.statementCoverageComprehensivelyAssessed != .yes || b.coverageConflicts b r then none else do
    let matched := b.statedAdditionalClaims.filter (·.demand == r)
    let amounts ← matched.mapM fun c =>
      match c.legallyAccountedForByThisStatement with
      | .yes => c.accountedCents.value?
      | .no => some 0
      | _ => none
    return amounts.foldl max 0

structure StatementLedger where
  ref : AccountingRef
  investigatedThrough : Tick
  statements : List BillDelivery := []
  investigatedAllApplicableStatements : Evidence := .unknown
  deriving Repr

def StatementLedger.noticeTiming (f : StatementLedger) (b : BillDelivery) (p : AccountingPeriod)
    (cal : AccountingCalendar) (t : Tick) : Guard :=
  if f.statements.any (b.receiptConflicts ·) then
    fact notifySource "Zugang desselben Abrechnungsdokuments bei dem konkret bezeichneten Zustellvorgang ist widersprüchlich belegt" .disputed
  else b.timely p cal t

def StatementLedger.amountConflict (f : StatementLedger) (p : AccountingPeriod) (cal : AccountingCalendar)
    (t : Tick) (demand : ChargeDemandRef) : Bool :=
  let relevant := f.statements.filter (·.ref == p.ref)
  relevant.any fun b => !(f.noticeTiming b p cal t).established false &&
    relevant.any (b.coverageConflicts · demand)

def StatementLedger.timely (f : StatementLedger) (p : AccountingPeriod) (cal : AccountingCalendar) (t : Tick)
    (coverage : BillDelivery → Guard) : Guard :=
  let src := notifySource
  if f.ref != p.ref then gap src "Mitteilungsverzeichnis für denselben Abrechnungszeitraum"
  else .any (((f.statements.filter (·.ref == p.ref)).map fun b => .all [f.noticeTiming b p cal t,coverage b]) ++
    [deadline (p.landlordDeadline cal) src "Fristende für die Vollständigkeit des Mitteilungsverzeichnisses" fun cutoff =>
      fact src "Bis zum Ablauf der gesetzlichen Frist kann eine weitere einschlägige Mitteilung vorliegen"
        (if cutoff ≤ f.investigatedThrough && f.investigatedThrough ≤ t then
          absentEvidence f.investigatedAllApplicableStatements else .unknown)])

def StatementLedger.knownTimelyAmount (f : StatementLedger) (p : AccountingPeriod) (cal : AccountingCalendar)
    (t : Tick) (demand : ChargeDemandRef) : Option Nat := do
  let cutoff ← p.landlordDeadline cal
  if f.ref != p.ref || f.investigatedAllApplicableStatements != .yes ||
      f.investigatedThrough < cutoff || t < f.investigatedThrough || f.amountConflict p cal t demand then none else do
    let matching := f.statements.filter (·.ref == p.ref)
    let amounts ← matching.mapM fun b =>
      let timely := f.noticeTiming b p cal t
      if timely.established then b.knownAccountedAmount demand
      else if timely.established false then some 0 else none
    return amounts.foldl max 0

structure OperatingAccounts where
  lease : LeaseContext
  agreement : BillingAgreement
  period : AccountingPeriod
  landlordCalendar : AccountingCalendar
  reviewedAt : Tick
  statements : StatementLedger
  deriving Repr

def OperatingAccounts.scope (c : OperatingAccounts) (src : String) : Guard :=
  c.period.scope c.lease c.agreement c.reviewedAt src

def OperatingAccounts.findings (c : OperatingAccounts) : List (Branch String) :=
  let subject := c.period.ref.label
  let deadlineReached := deadline (c.period.landlordDeadline c.landlordCalendar) notifySource
    "Kalendarischer Ablauf der zwölf Monate nach Ende des Abrechnungszeitraums" fun cutoff =>
      .check "Die Frist ist bis zur Bewertung abgelaufen" (cutoff ≤ c.reviewedAt)
  let timely := c.statements.timely c.period c.landlordCalendar c.reviewedAt (fun _ => .top)
  let time := some c.reviewedAt
  [emit "advance-payments-must-be-accounted-for-annually" [yearlySource] subject
      "Die Vorauszahlungen für Betriebskosten müssen jährlich abgerechnet werden." (c.scope yearlySource) time,
   emit "annual-accounting-must-observe-economic-efficiency" [economicalSource,yearlySource] subject
      "Die Betriebskostenabrechnung muss den Grundsatz der Wirtschaftlichkeit beachten." (c.scope economicalSource) time,
   emit "accounted-costs-meet-economic-efficiency" [economicalSource] subject
      "Die bezeichnete Betriebskostenabrechnung beachtet im geprüften Umfang den Grundsatz der Wirtschaftlichkeit."
      (.all [c.scope economicalSource,fact economicalSource "Die tatsächlich abgerechneten Kosten sind wirtschaftlich"
        c.period.economicalAccounting]) time,
   emit "annual-accounting-was-notified-in-time" [notifySource] subject
      "Der Vermieter hat die Abrechnung spätestens mit Ablauf des zwölften Monats nach Ende des Abrechnungszeitraums mitgeteilt."
      (.all [c.scope notifySource,timely]) time,
   emit "annual-accounting-was-not-notified-in-time" [notifySource] subject
      "Die zwölfmonatige Mitteilungsfrist ist ohne nachgewiesene fristgemäße Abrechnung verstrichen; die fristgerechte Mitteilung ist vollständig ermittelt."
      (.all [c.scope notifySource,deadlineReached,.deny timely]) (c.period.landlordDeadline c.landlordCalendar),
   emit "landlord-owes-no-partial-billing-of-those-advances" [partialSource,yearlySource] subject
      "Für diese Vorauszahlungen ist der Vermieter nach § 556 Abs. 3 Satz 4 zu Teilabrechnungen nicht verpflichtet."
      (c.scope partialSource) time]

structure AdditionalClaim where
  key : ChargeDemandRef
  asserted : Occurrence
  claimant : String
  requestedCents : Datum Nat := .unknown
  legallyAnAdditionalClaimFromTheseAdvances : Evidence := .unknown
  landlordResponsibleForDelay : Evidence := .unknown
  deriving Repr

def AdditionalClaim.newAmount (d : AdditionalClaim) (c : OperatingAccounts) : Option Nat := do
  if d.key.ref != c.period.ref || d.key.id.isEmpty then none else do
    let requested ← d.requestedCents.value?
    let covered ← c.statements.knownTimelyAmount c.period c.landlordCalendar c.reviewedAt d.key
    return requested - covered

def AdditionalClaim.late (d : AdditionalClaim) (c : OperatingAccounts) : Guard :=
  let src := landlordExclusionSource
  if d.key.ref != c.period.ref || d.key.id.isEmpty || d.claimant != c.lease.key.landlord then
    gap src "Nachforderung dieses Vermieters aus genau der bezeichneten Vorauszahlungsabrechnung"
  else .all [c.scope src,observed d.asserted c.reviewedAt src "Vermieter macht die Nachforderung tatsächlich geltend",
    fact src "Die konkrete Forderung ist rechtlich eine Nachforderung aus den bezeichneten Betriebskostenvorauszahlungen"
      d.legallyAnAdditionalClaimFromTheseAdvances,
    deadline (c.period.landlordDeadline c.landlordCalendar) src "Fristende für gerade diese Abrechnungsperiode" fun cutoff =>
      let assertedAfter := if d.asserted.established == .yes then
        Guard.check "Diese Nachforderung wurde nach Ablauf der Frist geltend gemacht" (cutoff ≤ d.asserted.atTime)
        else .top
      .all [assertedAfter, d.requestedCents.checked "Konkret geltend gemachter Mehrbetrag in Cent" [src] fun cents =>
        let fullyCovered := c.statements.timely c.period c.landlordCalendar c.reviewedAt (·.includes d.key cents)
        let excess := if c.statements.amountConflict c.period c.landlordCalendar c.reviewedAt d.key then
            fact src "Rechtzeitig abgerechneter Betrag desselben Forderungsteils ist für dieselbe Abrechnung widersprüchlich belegt" .disputed
          else if fullyCovered.established then Guard.bottom else
            if fullyCovered.gaps.any (·.evidence == .disputed) then
              fact src "Eine für diesen Forderungsteil rechtzeitig relevante Abrechnung ist widersprüchlich belegt" .disputed
            else deadline (d.newAmount c) src "Belegte Differenz zur rechtzeitig abgerechneten Nachforderung" fun amount =>
              .check "Nach Fristablauf wird ein zusätzlicher, rechtzeitig noch nicht abgerechneter Mehrbetrag verlangt" (amount > 0)
        .all [.check "Der rechtlich geltend gemachte Mehrbetrag ist positiv" (cents > 0),
          excess]]]

def AdditionalClaim.findings (d : AdditionalClaim) (c : OperatingAccounts) : List (Branch String) :=
  let late := d.late c
  let responsibility := fact landlordExcuseSource "Der Vermieter hat die verspätete Geltendmachung zu vertreten" d.landlordResponsibleForDelay
  let subject := c.period.ref.label ++ " · " ++ d.key.id
  let amount := match d.newAmount c with | some cents => s!" von {cents} Cent" | none => ""
  [emit "late-additional-claim-by-landlord-is-excluded" [landlordExclusionSource,landlordExcuseSource,notifySource] subject
      s!"Die erst verspätet geltend gemachte zusätzliche Forderung{amount} ist ausgeschlossen, weil der Vermieter die Verspätung zu vertreten hat."
      (.all [late,responsibility]) (some d.asserted.atTime),
   emit "unattributable-delay-saves-additional-landlord-claim-from-this-exclusion" [landlordExcuseSource,landlordExclusionSource] subject
      s!"Der Ausschluss nach § 556 Abs. 3 Satz 3 greift für die erst verspätet geltend gemachte zusätzliche Forderung{amount} mangels Vertretenmüssens nicht."
      (.all [late,.deny responsibility]) (some d.asserted.atTime)]

structure TenantObjection where
  ref : AccountingRef
  bill : String
  id : String
  sender : String
  recipient : String
  communicated : CivilOccurrence
  legallyObjectionAgainstThisAccounting : Evidence := .unknown
  tenantResponsibleForDelay : Evidence := .unknown
  deriving Repr

def TenantObjection.timing (o : TenantObjection) (c : OperatingAccounts) (received : BillDelivery)
    (cal : AccountingCalendar) : Guard × Guard :=
  let src := tenantDeadlineSource
  if o.ref != c.period.ref || o.bill != received.id || o.id.isEmpty || o.sender != c.lease.key.tenant ||
      o.recipient != c.lease.key.landlord then
    let unknown := gap src "Einwendung zu genau dieser zugegangenen Abrechnung zwischen diesen Beteiligten"
    (unknown,unknown)
  else
    let basis := .all [c.scope src,received.applies c.period c.reviewedAt src,
      dated o.communicated c.reviewedAt src "Einwendung ist dem Vermieter mitgeteilt worden",
      fact src "Vorgang gilt rechtlich als Einwendung gegen diese konkret bezeichnete Abrechnung" o.legallyObjectionAgainstThisAccounting]
    let atTime := fun (notYet : Tick → Tick → Bool) (label : String) =>
      if received.delivered.event.established != .yes || o.communicated.event.established != .yes then
        gap src "Nachweis des Abrechnungszugangs und der Mitteilung dieser Einwendung"
      else deadline (cal.firstLateDay received.delivered.civil.day) src "Zwölfmonatsfrist ab Zugang dieser Abrechnung" fun cutoff =>
        if o.communicated.event.atTime < received.delivered.event.atTime then
          gap src "Rechtliche Einordnung einer Einwendung vor Zugang der Abrechnung"
        else .check label (notYet o.communicated.event.atTime cutoff)
    (.all [basis,atTime (· < ·) "Mitteilung der Einwendung liegt bis zum Ablauf des zwölften Monats nach dem Zugang vor"],
      .all [basis,atTime (fun instant cutoff => cutoff ≤ instant) "Einwendung wurde nach Ablauf der Frist mitgeteilt"])

def TenantObjection.findings (o : TenantObjection) (c : OperatingAccounts) (received : BillDelivery)
    (cal : AccountingCalendar) : List (Branch String) :=
  let (timely,late) := o.timing c received cal
  let responsibility := fact tenantExcuseSource "Der Mieter hat die verspätete Mitteilung seiner Einwendung zu vertreten" o.tenantResponsibleForDelay
  let time := some o.communicated.event.atTime
  let subject := c.period.ref.label ++ " · " ++ o.id
  [emit "tenant-objection-communicated-before-own-deadline" [tenantDeadlineSource] subject
      "Die Einwendung wurde innerhalb von zwölf Monaten nach Zugang dieser Abrechnung mitgeteilt." timely time,
   emit "late-tenant-objection-is-excluded" [tenantExclusionSource,tenantDeadlineSource,tenantExcuseSource] subject
      "Die nach Fristablauf mitgeteilte Einwendung kann nicht mehr geltend gemacht werden, weil der Mieter die Verspätung zu vertreten hat."
      (.all [late,responsibility]) time,
   emit "unattributable-delay-saves-objection-from-this-exclusion" [tenantExcuseSource,tenantExclusionSource,tenantDeadlineSource] subject
      "Der Ausschluss nach § 556 Abs. 3 Satz 6 greift für die konkret verspätete Einwendung mangels Vertretenmüssens nicht."
      (.all [late,.deny responsibility]) time]

structure InspectionRequest where
  ref : AccountingRef
  statement : String
  tenant : String
  landlord : String
  made : Occurrence
  reviewedAt : Tick
  legallyAppropriateDemand : Evidence := .unknown
  underlyingRecordsIdentified : Evidence := .unknown
  deriving Repr

def InspectionRequest.findings (r : InspectionRequest) (l : LeaseContext) (p : AccountingPeriod)
    (received : BillDelivery) : List (Branch String) :=
  let src := inspectionSource
  let subject := p.ref.label ++ " · " ++ received.id
  let relevant := if r.ref != p.ref || r.ref.lease != l.key || received.ref != p.ref || r.statement != received.id ||
        r.tenant != l.key.tenant || r.landlord != l.key.landlord || r.statement.isEmpty then
      gap src "Belege der bezeichneten Abrechnung und Verlangen des richtigen Mieters gegenüber dem Vermieter"
    else .all [residentialContract l r.reviewedAt src,
      fact src "Die fraglichen Belege liegen genau dieser Betriebskostenabrechnung zugrunde" r.underlyingRecordsIdentified]
  let demand := .all [relevant,observed r.made r.reviewedAt src "Der Mieter hat die Einsicht in diese Belege verlangt",
    fact src "Das Begehren auf Einsicht ist rechtlich für diese Abrechnung und diese Belege einschlägig" r.legallyAppropriateDemand]
  [emit "landlord-owes-inspection-of-underlying-records" [src] subject
      "Der Vermieter muss dem Mieter auf Verlangen Einsicht in die Belege zu genau dieser Abrechnung gewähren."
      demand (some r.made.atTime),
   emit "landlord-may-make-underlying-records-available-electronically" [electronicSource,src] subject
      "Der Vermieter darf diese der Abrechnung zugrunde liegenden Belege elektronisch bereitstellen."
      relevant (some r.reviewedAt)]

end GermanLegalLean.BGB.LeaseOperatingStatements
