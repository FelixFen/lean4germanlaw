import GermanLegalLean.Statutes.BGB.CustodyReturn

namespace GermanLegalLean.BGB.CustodyRemuneration

open CustodyAgreements
open CustodyReturn (Period)
open PaidBusinessManagement (fact gap chronology)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev endSource := "bgb.699.1.1.agreed-fee-due-on-termination-of-storage"
abbrev periodsSource := "bgb.699.1.2.periodic-fee-due-after-each-period"
abbrev earlySource := "bgb.699.2.1.partial-fee-corresponding-to-performance-on-early-ending"
abbrev exceptionSource := "bgb.699.2.1.different-fee-agreement-can-replace-early-ending-rule"

inductive AgreedFee where
  | express (agreed : Occurrence) (legallyAgreedForThisSpecificCustody : Evidence)
      (agreedBeforeFeeTriggerAtSharedMark : Evidence)
  | implied (circumstances : FeeReview)
  | noFee (legallyExcludedFee : Evidence)
  | unknown | disputed
  deriving Repr

inductive Calculation where
  | fixedTotal (contractAmountCents : Datum Nat)
  | perPeriod (chargedIndividually : Evidence)
  | unknown | disputed
  deriving Repr

structure Fee where
  ref : Ref
  feeId : String
  basis : AgreedFee
  structureOfAmount : Calculation
  deriving Repr

def Fee.boundAt (f : Fee) (c : Contract) (trigger : Occurrence) (source : String) : Guard := .all [
  c.formed source,
  .check "Vergütungsposition gehört genau zu der bezeichneten Verwahrung" (f.ref == c.ref && !f.feeId.isEmpty),
  match f.basis with
  | .express agreed valid shared => .all [
    ({ref := f.ref,event := agreed} : Point).bound c.ref c.asOf source "Die konkrete Vergütungsabrede ist tatsächlich geschlossen",
    chronology source [c.concluded,agreed,trigger],
    followsOrCoincides source "Die konkrete Vergütungsabrede gilt für den betreffenden Fälligkeitszeitpunkt bereits"
      agreed trigger shared,
    fact source "Vereinbarte Vergütung ist für diese Vertragspartner und diese Verwahrung rechtlich einschlägig" valid]
  | .implied conditions => conditions.implied c
  | .noFee known =>
    if known == .yes then .deny (fact source "Eine Vergütung für die konkret bezeichnete Aufbewahrung ist ausdrücklich ausgeschlossen" known)
    else if known == .disputed then fact source "Entgeltlichkeit der konkret bezeichneten Verwahrung ist streitig" known
    else gap source "Ob eine Vergütung für diese konkrete Aufbewahrung rechtlich vereinbart ist"
  | .unknown => gap source "Vereinbarte Vergütung der konkret bezeichneten Aufbewahrung"
  | .disputed => fact source "Vereinbarte Vergütung für diese konkrete Aufbewahrung ist streitig" .disputed]

def Fee.events (f : Fee) (c : Contract) : List Occurrence :=
  if f.ref != c.ref then [] else
    match f.basis with | .express agreed valid _ => if valid == .yes then [agreed] else [] | _ => []

structure Ending where
  atEnd : Point
  relatesToFee : String
  legallyEndedPreciselyThisCustody : Evidence := .unknown
  afterDepositAtSharedMark : Evidence := .unknown
  afterConclusionAtSharedMark : Evidence := .unknown
  deriving Repr

def Ending.bound (e : Ending) (c : Contract) (d : Deposit) (f : Fee) (source : String) : Guard := .all [
  d.safekeepingOwed c,
  e.atEnd.bound c.ref c.asOf source "Aufbewahrung der konkreten Sache ist rechtlich und tatsächlich beendet",
  .check "Die tatsächliche Beendigung gehört zur konkret vereinbarten Vergütung" (e.relatesToFee == f.feeId),
  chronology source ([c.concluded,d.handover,e.atEnd.event] ++ f.events c),
  followsOrCoincides source "Die konkrete Aufbewahrung endet bei oder nach tatsächlicher Übergabe"
    d.handover e.atEnd.event e.afterDepositAtSharedMark,
  followsOrCoincides source "Die konkret beendete Aufbewahrung folgt dem rechtlich wirksamen Vertragsbeginn"
    c.concluded e.atEnd.event e.afterConclusionAtSharedMark,
  fact source "Rechtliche Beendigung betrifft genau diese Aufbewahrung und nicht nur einen abweichenden Vorgang" e.legallyEndedPreciselyThisCustody,
  f.boundAt c e.atEnd.event source]

def Ending.ordinaryFixedFeeDue (e : Ending) (c : Contract) (d : Deposit) (f : Fee) (p : Period) (next : Nat → Guard) : Guard := .all [
  e.bound c d f endSource,
  c.correspondingRule .feeAfterEnd e.atEnd.event.atTime endSource,
  (match p with
  | .indefinite known => fact endSource "Keine bestimmte Zeit für diese Aufbewahrung vereinbart" known
  | .fixed t => .all [chronology endSource ([c.concluded,d.handover,e.atEnd.event,t.agreed] ++ f.events c),
      t.withEndAt c e.atEnd.event endSource fun contractualEnd =>
        .check "Für die gewöhnliche volle Vergütung ist die bestimmte Zeit bei Beendigung bereits abgelaufen"
          (contractualEnd ≤ e.atEnd.event.atTime)]
  | .unknown => gap endSource "Bestimmte Aufbewahrungszeit und Frage einer möglichen vorzeitigen Beendigung"
  | .disputed => fact endSource "Vorzeitiges Ende dieser Aufbewahrung ist streitig" .disputed),
  match f.structureOfAmount with
  | .fixedTotal cents => cents.checked "Rechtlich zugeordnete Gesamtvergütung in Euro-Cent" [endSource] fun amount =>
      .all [.check "Vereinbarte Zahlung hat einen positiven Betrag" (0 < amount),next amount]
  | .perPeriod _ => .bottom
  | .unknown => gap endSource "Ob die konkrete Vergütung als Gesamtbetrag vereinbart ist"
  | .disputed => fact endSource "Vereinbarte Bemessungsgrundlage der Vergütung ist streitig" .disputed]

structure ChargePeriod where
  ref : Ref
  feeId : String
  sliceId : String
  beginsAt : Tick
  legallyEndsAt : Datum Tick
  usableForThisPeriodAfterActualPreservation : Evidence := .unknown
  periodRateCents : Datum Nat
  deriving Repr

def ChargePeriod.due (s : ChargePeriod) (c : Contract) (d : Deposit) (f : Fee) (untilEnd : Point)
    (next : Nat → Guard) : Guard := .all [
  d.safekeepingOwed c,
  c.correspondingRule .periodicFee untilEnd.event.atTime periodsSource,
  untilEnd.bound c.ref c.asOf periodsSource "Der konkret bezifferte Vergütungsabschnitt ist abgelaufen",
  .check "Vergütung betrifft genau den betrachteten Zeitabschnitt und dieselbe vereinbarte Verwahrung"
    (s.ref == c.ref && s.feeId == f.feeId && !s.sliceId.isEmpty),
  (match f.structureOfAmount with
  | .perPeriod agreed => fact periodsSource "Vergütung wurde vertraglich nach genau zu bestimmenden Zeitabschnitten bemessen" agreed
  | .fixedTotal _ => .bottom
  | .unknown => gap periodsSource "Zeitabschnittliche Bemessung der vertraglichen Vergütung"
  | .disputed => fact periodsSource "Ob die Vergütung in Zeitabschnitten bemessen wurde ist streitig" .disputed),
  s.legallyEndsAt.checked "Rechtlich maßgebliches Ende des einzelnen vertraglichen Vergütungsabschnitts" [periodsSource] fun last => .all [
    .check "Konkret vereinbarter Abschnitt ist vollständig abgelaufen und wird bis zu seinem tatsächlich zugeordneten Ende beurteilt"
      (d.handover.atTime ≤ s.beginsAt && c.concluded.atTime ≤ s.beginsAt && s.beginsAt < last && untilEnd.event.atTime == last),
    chronology periodsSource ([c.concluded,d.handover,untilEnd.event] ++ f.events c),
    f.boundAt c untilEnd.event periodsSource,
    fact periodsSource "Geprüfter Einzelabschnitt ist eine tatsächlich einschlägige Vergütungsperiode dieser Aufbewahrung"
      s.usableForThisPeriodAfterActualPreservation,
    s.periodRateCents.checked "Vergütung für genau diesen abgelaufenen Abschnitt in Euro-Cent" [periodsSource] fun amount =>
      .all [.check "Abgelaufener Abschnitt ist mit einer positiven Zahlung bemessen" (0 < amount),next amount]]]

structure PerformedShare where
  ref : Ref
  feeId : String
  termination : Occurrence
  thisFeeBasisBeforeProration : Datum Nat
  correspondingPartCents : Datum Nat
  valuedPreciselyTheServicesUntilActualEnding : Evidence := .unknown
  allAlreadyDueSegmentsAreDistinctFromThisShare : Evidence := .unknown
  deriving Repr

def PerformedShare.withAmount (s : PerformedShare) (c : Contract) (f : Fee) (e : Ending) (next : Nat → Guard) : Guard := .all [
  .check "Ermittelter Teilleistungswert betrifft genau diese Vergütung und tatsächliche Beendigung"
    (s.ref == c.ref && s.feeId == f.feeId && sameEvent s.termination e.atEnd.event),
  chronology earlySource [c.concluded,e.atEnd.event,s.termination],
  (if s.termination.established == .no && e.atEnd.event.established == .yes then
    fact earlySource "Die Aufwandsberechnung verneint ausdrücklich das positiv belegte Ende derselben Verwahrung" .disputed
  else .top),
  fact earlySource "Der angesetzte Teil entspricht den tatsächlichen Leistungen bis zu genau dieser vorzeitigen Beendigung"
    s.valuedPreciselyTheServicesUntilActualEnding,
  .all [s.thisFeeBasisBeforeProration.checked "Belegte Vergleichsvergütung für genau diese Teilposition" [earlySource] fun total => .all [
    (match f.structureOfAmount with
    | .fixedTotal stated => stated.checked "Vereinbarte volle Vergütung für die konkret bewertete Leistung" [earlySource] fun agreed =>
        .check "Bewertungsgrundlage stimmt betragsmäßig mit der vereinbarten Leistung überein" (agreed == total)
    | .perPeriod established => .all [fact earlySource "Teilleistung wird innerhalb der vereinbarten zeitabschnittlichen Vergütung bewertet" established,
      fact earlySource "Der Teilbetrag enthält keinen bereits selbständig für einen anderen Zeitabschnitt fälligen Vergütungsbetrag"
        s.allAlreadyDueSegmentsAreDistinctFromThisShare]
    | .unknown => gap earlySource "Die betroffene Gesamt- oder Abschnittsvergütung ist für den Leistungsanteil zu bestimmen"
    | .disputed => fact earlySource "Vergleichsvergütung für die Teilposition ist streitig" .disputed),
    s.correspondingPartCents.checked "Den tatsächlich erbrachten Leistungen entsprechender Teil in Euro-Cent" [earlySource] fun amount =>
      .all [.check "Vergütungsteil ist positiv und überschreitet die Vergleichsvergütung nicht" (0 < amount && amount ≤ total),next amount]]]]

structure DifferentEarlyTerms where
  ref : Ref
  feeId : String
  agreed : Occurrence
  agreedAmountCentsForThisEnding : Datum Nat
  validDeviationForThisSpecificEarlyEnding : Evidence := .unknown
  beforeEndingAtSharedMark : Evidence := .unknown
  deriving Repr

inductive EarlyTerms where
  | statutory (contractDoesNotDisplaceTheOrdinaryProportion : Evidence)
  | contract (clauses : DifferentEarlyTerms)
  | unknown | disputed
  deriving Repr

def Ending.earlyFee (e : Ending) (c : Contract) (d : Deposit) (f : Fee) (period : CustodyReturn.FixedPeriod)
    (review : EarlyTerms) (share : PerformedShare) (next : Nat → Guard) : Guard := .all [
  e.bound c d f earlySource,
  c.correspondingRule .earlyEndFee e.atEnd.event.atTime earlySource,
  chronology earlySource ([c.concluded,d.handover,e.atEnd.event,period.agreed] ++ f.events c),
  period.withEndAt c e.atEnd.event earlySource fun ends => .all [
    .check "Aufbewahrung endete vor dem konkret bestimmten Ende ihrer Dauer" (e.atEnd.event.atTime < ends),
    match review with
    | .statutory default => .all [
      fact earlySource "Die Vergütungsabrede ordnet für diese vorzeitige Beendigung keine andere Vergütung an" default,
      share.withAmount c f e next]
    | .contract change => .all [
      .check "Abweichung betrifft genau diese Vergütungsabrede und beendete Aufbewahrung"
        (change.ref == c.ref && change.feeId == f.feeId),
      ({ref := change.ref,event := change.agreed} : Point).bound c.ref c.asOf exceptionSource "Konkrete abweichende Vereinbarung ist tatsächlich getroffen",
      chronology exceptionSource ([c.concluded,d.handover,e.atEnd.event,change.agreed,period.agreed] ++ f.events c),
      followsOrCoincides exceptionSource "Die abweichende Vergütungsabrede wirkt beim konkreten vorzeitigen Ende bereits"
        change.agreed e.atEnd.event change.beforeEndingAtSharedMark,
      fact exceptionSource "Vereinbarung bestimmt wirksam eine andere Vergütung für genau diese vorzeitige Beendigung"
        change.validDeviationForThisSpecificEarlyEnding,
      change.agreedAmountCentsForThisEnding.checked "Abweichend für genau diese vorzeitige Beendigung festgelegte Euro-Vergütung" [exceptionSource] fun amount =>
        .all [.check "Wirksam abweichend geschuldeter Zahlungsbetrag ist positiv" (0 < amount),next amount]]
    | .unknown => gap exceptionSource "Abweichende Bestimmung der Vergütung für dieses tatsächliche vorzeitige Ende"
    | .disputed => fact exceptionSource "Andere wirksame Bestimmung für diese vorzeitig beendete Verwahrung ist streitig" .disputed]]

end GermanLegalLean.BGB.CustodyRemuneration
