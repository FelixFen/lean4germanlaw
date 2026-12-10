import GermanLegalLean.Statutes.BGB.ResidentialRentAgreements
import GermanLegalLean.Statutes.BGB.ModernisationFollowUp

namespace GermanLegalLean.BGB.ComparativeRentIncrease

open ResidentialRentAgreements (Scope UnilateralDemand ProtectedRentClause premise missing issue)
open LeaseObligationsAndRentReduction (LeaseRef)
open AvoidanceGrounds (Moment Observation)
open Obligations (Datum)
open Deadlines (Date dateText)
open RentCapAndDesignation (Area Land)
open ModernisationFollowUp (CalendarPolicy DeadlineWindow)

abbrev consentSource := "bgb.558.1.1.consent-up-to-local-comparable-rent"
abbrev unchangedSource := "bgb.558.1.1.fifteen-months-unchanged-at-effective-date"
abbrev waitSource := "bgb.558.1.2.earliest-demand-one-year-after-increase"
abbrev ignoreSource := "bgb.558.1.3.increases-under-559-to-560-disregarded"
abbrev marketSource := "bgb.558.2.1.local-comparable-rent-from-eligible-six-year-observations"
abbrev restrictedSource := "bgb.558.2.2.legally-or-by-subsidy-fixed-rents-excluded"
abbrev capSource := "bgb.558.3.1.twenty-percent-cap-within-three-years"
abbrev reducedSource := "bgb.558.3.2.fifteen-percent-in-properly-designated-endangered-area"
abbrev ordinanceSource := "bgb.558.3.3.state-government-designation-for-up-to-five-years"
abbrev reliefSource := "bgb.558.4.1.cap-exemption-after-binding-ends"
abbrev legacySource := "bgb.558.4.1.1.ausgleichspflicht-ended-due-to-end-of-public-binding"
abbrev amountSource := "bgb.558.4.1.2.exemption-up-to-last-compensation"
abbrev informationSource := "bgb.558.4.2.information-demand-earliest-four-months-with-one-month-response"
abbrev promotionSource := "bgb.558.4.3.corresponding-exemption-under-wofg-and-state-law"
abbrev fundsSource := "bgb.558.5.1.annual-deduction-of-third-party-funds"
abbrev grantSource := "bgb.558.5.1.eight-percent-for-paragraph-one-grant"
abbrev protectionSource := "bgb.558.6.1.adverse-agreement-ineffective"

private def openingTick (day : Date) : Option Tick := (Moment.mk day 0).tick?
private def onOrBefore (a b : Date) : Bool := (compare a b).isLE
private def before (a b : Date) : Bool := (compare a b).isLT

private def covered (source label : String) (evidence : Evidence) : Guard :=
  if evidence == .no then missing source label else premise source label evidence

private def withTime (event : Observation) (source label : String) (read : Moment → Guard) : Guard :=
  match event with
  | .occurred time => read time
  | .absent => premise source label .no
  | .unknown => missing source label
  | .disputed => premise source label .disputed

structure Demand where
  base : UnilateralDemand
  received : Observation := .unknown
  legallyReceivedAsThisDemand : Evidence := .unknown
  intendedStart : Datum Date := .unknown
  requestedMonthlyCents : Datum Nat := .unknown
  rentComponentsComparableToMarket : Evidence := .unknown
  deriving Repr

def Demand.subject (d : Demand) : String := d.base.lease.subject ++ " · " ++ d.base.id

def Demand.sameDemand (d : Demand) (lease : LeaseRef) (id : String) (source : String) : Guard :=
  if d.base.lease == lease && d.base.id == id then .top
  else missing source "Beleg für dieses Mietverhältnis und dasselbe Zustimmungsverlangen"

def Demand.delivered (d : Demand) (s : Scope) : Guard := .all [d.base.bound s,
  (match d.base.statutoryRoute with
   | .comparativeRent558 => .top
   | .unknown => missing consentSource "Das bezeichnete Verlangen ist rechtlich auf § 558 gestützt"
   | .disputed => premise consentSource "Rechtsgrund des bezeichneten Verlangens ist streitig" .disputed
   | _ => .bottom),
  d.received.seen s.atTime "Das konkrete Zustimmungsverlangen ging dem bezeichneten Mieter zu" [consentSource],
  premise consentSource "Der Zugang ist rechtlich genau diesem Verlangen und diesem Mieter zugeordnet"
    d.legallyReceivedAsThisDemand,
  s.during d.received consentSource,
  withTime d.base.made consentSource "Abgabe des Zustimmungsverlangens" fun issued =>
    withTime d.received consentSource "Zugang des Zustimmungsverlangens" fun received =>
      .check "Der Zugang liegt zeitlich seit Abgabe des Verlangens" (issued.noLaterThan received)]

def Demand.permittedRoute (d : Demand) (s : Scope) : Guard := .all [d.delivered s,
  .deny (.any [d.base.agreedExclusion,d.base.circumstantialExclusion])]

def Demand.proposedDay (d : Demand) (s : Scope) (source : String) (read : Date → Guard) : Guard :=
  d.intendedStart.checked "Bezeichneter Tag, zu dem die Erhöhung eintreten soll" [source] fun day => .all [
    withTime d.received source "Zugang des Zustimmungsverlangens" fun event =>
      .check "Der vorgesehene Beginn liegt frühestens nach dem Zugangstag" (before event.day day),
    (match openingTick day with
     | some t => s.lease.period.contains t source "Laufzeit dieses Mietverhältnisses am vorgesehenen Beginn"
     | none => missing source "Kalendarische Zuordnung des vorgesehenen Beginns zur Mietzeit"),
    read day]

inductive ClockKind where
  | earlierRelevantIncrease | otherRelevantChange
  | disregardUnder559Through560 (route : ResidentialRentAgreements.IncreaseBasis) (qualified : Evidence)
  | unknown | disputed
  deriving Repr

structure ClockChange where
  lease : LeaseRef
  id : String
  knownSince : Observation := .unknown
  startsOn : Datum Date := .unknown
  fixedOrLegallyEffectiveForThisLease : Evidence := .unknown
  category : ClockKind := .unknown
  deriving Repr

inductive WaitQuestion where
  | unchangedAtProposedStart | mayDemandAtReceipt
  deriving BEq, Repr

def WaitQuestion.source : WaitQuestion → String
  | .unchangedAtProposedStart => unchangedSource
  | .mayDemandAtReceipt => waitSource

def WaitQuestion.months : WaitQuestion → Nat
  | .unchangedAtProposedStart => 15
  | .mayDemandAtReceipt => 12

def ClockChange.withinException (c : ClockChange) (s : Scope) : Guard :=
  match c.category with
  | .disregardUnder559Through560 route verified => .all [
      .check "Gesondert bezeichnete Änderung derselben Miete" (c.lease == s.lease.key && !c.id.isEmpty),
      .check "Benannter Erhöhungsweg fällt unter §§ 559 bis 560"
        (route == .modernisation559 || route == .simplified559c || route == .heatingModernisation559e || route == .operatingCosts560),
      route.appliesInScope s,
      premise ignoreSource "Die Änderung ist rechtlich eine Erhöhung auf dem bezeichneten Weg" verified]
  | .earlierRelevantIncrease | .otherRelevantChange => .bottom
  | .unknown => missing ignoreSource "Rechtlich geprüfte Einordnung der Mietänderung"
  | .disputed => premise ignoreSource "Einordnung der Mietänderung ist streitig" .disputed

def firstAfterMonths (day : Date) (months : Nat) : Option Date :=
  (Deadlines.periodEnd day .dayStart (.months months)).toOption.map (·.lastDay.addDays 1)

private def monthsPassed (source : String) (anchor checked : Date) (months : Nat) : Guard :=
  match firstAfterMonths anchor months with
  | none => missing source "Nach Kalendermonaten berechnete Fristgrenze"
  | some first => .all [
    .atom ⟨s!"{months} Kalendermonate seit {dateText anchor} sind ab {dateText first} verstrichen",
      .yes, .comparison, [source, Deadlines.scopeSource, Deadlines.dayStartSource, Deadlines.monthsSource, Deadlines.clipSource]⟩,
    .check "Der geprüfte Tag liegt ab der berechneten Grenze" (onOrBefore first checked)]

private def ClockChange.mayAffectDay (c : ClockChange) (day : Date) : Bool :=
  c.startsOn.value?.all (fun changed => onOrBefore changed day)

private def ClockChange.satisfiesClock (c : ClockChange) (s : Scope) (question : WaitQuestion)
    (day : Date) : Guard :=
  let source := question.source
  if c.lease != s.lease.key || c.id.isEmpty then
    missing source "Zugeordnete Änderung im Mietverlauf mit eigenem Beleg"
  else
    let effect := match c.fixedOrLegallyEffectiveForThisLease, c.knownSince with
      | .yes, .occurred known =>
        if known.noLaterThan s.atTime then .all [
          c.knownSince.seen s.atTime "Konkrete Miethöhe ist rechtlich festgelegt" [source],
          premise source "Die konkrete Miethöhe ist ab Tagesbeginn wirksam oder dafür rechtsverbindlich festgelegt" .yes]
        else missing source "Festlegung der Miethöhe ist für den Prüfzeitpunkt belegt"
      | .yes, .disputed => premise source "Zeit der Festlegung der Miethöhe ist streitig" .disputed
      | .yes, _ => missing source "Beleg für die rechtliche Festlegung der Miethöhe"
      | value, _ => premise source "Die konkrete Miethöhe ist ab Tagesbeginn wirksam oder dafür rechtsverbindlich festgelegt" value
    .any [.deny effect, c.withinException s,
      (match c.category, question with
       | .otherRelevantChange, .mayDemandAtReceipt => .top
       | _, _ => .bottom),
      c.startsOn.checked "Rechtlicher Beginn der bezeichneten Miethöhe" [source] fun changed =>
        monthsPassed source changed day question.months]

structure RentHistory where
  lease : LeaseRef
  demand : String
  initialRateSince : Datum Date := .unknown
  initialRentAtDayStart : Evidence := .unknown
  changes : List ClockChange := []
  completeThroughReceipt : Evidence := .unknown
  completeThroughProposedStart : Evidence := .unknown
  deriving Repr

def RentHistory.satisfies (h : RentHistory) (d : Demand) (s : Scope) (question : WaitQuestion) : Guard :=
  let source := question.source
  let atDate := fun day (received : Moment) =>
    let changes := h.changes.filter (·.mayAffectDay day)
    .all [
    h.initialRateSince.checked "Erster Tag der maßgeblichen Anfangsmiete" [source] fun start =>
      .all [premise source "Die Anfangsmiete ist rechtlich ab Tagesbeginn des angegebenen Tages anzusetzen"
           h.initialRentAtDayStart,
        (match openingTick start with
         | some tick => s.lease.during tick source
         | none => missing source "Zeitliche Zuordnung der Anfangsmiete zum Mietverhältnis"),
        .check "Die Anfangsmiete liegt bereits beim Zugang vor" (onOrBefore start received.day),
        monthsPassed source start day question.months],
    (if (changes.map (·.id)).eraseDups.length == changes.length then .top
     else premise source "Mehrere Einträge bezeichnen dieselbe Mietänderung, ihr genauer Verlauf ist streitig" .disputed),
    .all (changes.map (fun change => change.satisfiesClock s question day))]
  .all [d.sameDemand h.lease h.demand source,
    withTime d.received source "Zugangstag des Zustimmungsverlangens" fun received =>
      match question with
      | .mayDemandAtReceipt => .all [
        covered source "Für den Zeitraum bis zum Zugang sind die maßgeblichen Änderungen vollständig erfasst" h.completeThroughReceipt,
        .assumed "Im gewählten Monatsprofil beginnt die Wartezeit für das erste Verlangen mit der rechtlichen Anfangsmiete" true [source],
        atDate received.day received]
      | .unchangedAtProposedStart => .all [
        covered source "Für den Zeitraum bis zum vorgesehenen Beginn sind die maßgeblichen Änderungen vollständig erfasst"
          h.completeThroughProposedStart,
        d.proposedDay s source fun day => atDate day received]]

structure Municipality where
  land : Land
  name : String
  deriving BEq, Repr

def Municipality.inArea (m : Municipality) (area : Area) : Bool := m.land == area.land && m.name == area.municipality

inductive RentObservationKind where
  | agreed | changed (underSection560 : Evidence)
  | unknown | disputed
  deriving Repr

structure ComparisonFeatures where
  kind : Evidence := .unknown
  size : Evidence := .unknown
  fittings : Evidence := .unknown
  condition : Evidence := .unknown
  location : Evidence := .unknown
  energyFittings : Evidence := .unknown
  energyCondition : Evidence := .unknown
  deriving Repr

def ComparisonFeatures.comparable (f : ComparisonFeatures) : Guard := .all [
  premise marketSource "Vergleichbare Art des Wohnraums" f.kind,
  premise marketSource "Vergleichbare Größe" f.size,
  premise marketSource "Vergleichbare Ausstattung" f.fittings,
  premise marketSource "Vergleichbare Beschaffenheit" f.condition,
  premise marketSource "Vergleichbare Lage" f.location,
  premise marketSource "Vergleichbare energetische Ausstattung" f.energyFittings,
  premise marketSource "Vergleichbare energetische Beschaffenheit" f.energyCondition]

structure ComparableRent where
  relevantLease : LeaseRef
  id : String
  municipality : Municipality
  comparableMunicipality : Evidence := .unknown
  assessedFeatures : ComparisonFeatures
  marketRateForHousing : Evidence := .unknown
  legallyDeterminedAsHousing : Evidence := .unknown
  fixedByStatute : Evidence := .unknown
  fixedWithFundingCommitment : Evidence := .unknown
  settledOrChangedOn : Datum Date := .unknown
  kind : RentObservationKind := .unknown
  monthlyCents : Datum Nat := .unknown
  deriving Repr

def ComparableRent.restricted (p : ComparableRent) : Guard := .any [
  premise restrictedSource "Die betreffende Vergleichsmiete ist durch Gesetz festgelegt" p.fixedByStatute,
  premise restrictedSource "Die betreffende Vergleichsmiete ist im Zusammenhang mit einer Förderzusage festgelegt"
    p.fixedWithFundingCommitment]

def ComparableRent.eligible (p : ComparableRent) (lease : LeaseRef) (site : Area) (asOf : Date) : Guard :=
  if p.relevantLease != lease || p.id.isEmpty then
    missing marketSource "Zugeordnete konkrete Vergleichsbeobachtung"
  else .all [
    premise marketSource "Vergleichsbeobachtung betrifft eine übliche Vergütung" p.marketRateForHousing,
    premise marketSource "Vergleichsbeobachtung ist tatsächlich Wohnraum zugeordnet" p.legallyDeterminedAsHousing,
    .check "Gemeinde des beobachteten Mietverhältnisses ist bezeichnet" !p.municipality.name.isEmpty,
    .any [.check "Entgelt liegt in derselben Gemeinde" (p.municipality.inArea site),
      premise marketSource "Andere Gemeinde ist rechtlich als vergleichbar beurteilt" p.comparableMunicipality],
    p.assessedFeatures.comparable,
    p.settledOrChangedOn.checked "Tag der Vereinbarung oder Änderung dieses Vergleichsentgelts" [marketSource] fun observed =>
      let first := asOf.subYearsClip 6
      .check s!"Beobachtung vom {dateText observed} liegt zwischen {dateText first} und {dateText asOf}"
        (onOrBefore first observed && onOrBefore observed asOf),
    (match p.kind with
     | .agreed => .top
     | .changed underSection560 =>
       .deny (premise marketSource "Das Vergleichsentgelt ist nur durch eine Erhöhung nach § 560 geändert worden" underSection560)
     | .unknown => missing marketSource "Grund der Vereinbarung oder Änderung des Vergleichsentgelts"
     | .disputed => premise marketSource "Grund der Änderung des Vergleichsentgelts ist streitig" .disputed),
    .deny p.restricted,
    p.monthlyCents.checked "Bezeichneter vergleichbarer Mietbetrag" [marketSource] (fun _ => .top)]

inductive ComparisonBasis where
  | evaluatedObservations (observations : List ComparableRent)
  | identifiedLocalIndex (index : String) (usesEligibleMarketObservations : Evidence)
  | unknown | disputed
  deriving Repr

structure MarketAssessment where
  lease : LeaseRef
  demand : String
  location : Area
  asOf : Date
  legallyApplicableCurrentSixYearBasis : Evidence := .unknown
  appropriateLegalReferenceDate : Evidence := .unknown
  apartmentInThisArea : Evidence := .unknown
  comparableMonthlyCents : Datum Nat := .unknown
  comparableValueDerivedFromChosenBasis : Evidence := .unknown
  basis : ComparisonBasis := .unknown
  deriving Repr

def MarketAssessment.bound (m : MarketAssessment) (d : Demand) : Guard := .all [
  d.sameDemand m.lease m.demand marketSource,
  .check "Mietobjekt ist einer bestimmten Gemeinde oder einem Gemeindeteil zugeordnet" m.location.identified,
  premise marketSource "Die Wohnung liegt rechtlich im bezeichneten Gebiet" m.apartmentInThisArea,
  premise marketSource "Für diesen Vorgang gilt der gepinnte Sechsjahreszeitraum und kein älteres Übergangsregime"
    m.legallyApplicableCurrentSixYearBasis,
  premise marketSource s!"Der Stichtag {dateText m.asOf} ist gerade für dieses Zustimmungsverlangen maßgeblich"
    m.appropriateLegalReferenceDate]

def MarketAssessment.determined (m : MarketAssessment) (d : Demand) : Guard := .all [m.bound d,
  (match m.basis with
   | .evaluatedObservations rows => .all [
      if rows.isEmpty then missing marketSource "Bezeichnete Vergleichsbeobachtungen liegen vor" else .top,
      .check "Beobachtungskennungen sind eindeutig" ((rows.map (·.id)).eraseDups.length == rows.length),
      .all (rows.map (fun p => p.eligible m.lease m.location m.asOf))]
   | .identifiedLocalIndex index justified => .all [
      .check "Konkret benannter Mietspiegel oder vergleichbare Erhebung" !index.isEmpty,
      premise marketSource "Die bezeichnete Erhebung beruht für diese Wohnung auf dem gesetzlich eingegrenzten Vergleichsbestand" justified]
   | .unknown => missing marketSource "Tatsachengrundlage der ortsüblichen Vergleichsmiete"
   | .disputed => premise marketSource "Tatsachengrundlage der Vergleichsmiete ist streitig" .disputed),
  m.comparableMonthlyCents.checked "Vergleichsmiete als monatlicher, vergleichbarer Centbetrag" [marketSource] (fun _ => .top),
  premise marketSource "Die Art der Auswertung und das Ergebnis der Vergleichsmiete sind fachlich beurteilt"
    m.comparableValueDerivedFromChosenBasis]

structure Designation where
  id : String
  area : Area
  issuingLand : Land
  issued : Observation := .unknown
  authorizedUnderPinnedVersion : Evidence := .unknown
  enactedByStateGovernment : Evidence := .unknown
  enactedAsRegulation : Evidence := .unknown
  adequateSupplyAtReasonableTermsParticularlyAtRisk : Evidence := .unknown
  startsOn : Datum Date := .unknown
  firstExcludedDay : Datum Date := .unknown
  legallyInForceForThisPeriod : Evidence := .unknown
  deriving Repr

def Designation.durationAllowed (r : Designation) : Guard :=
  r.startsOn.checked "Rechtlich bestimmter erster Geltungstag" [ordinanceSource] fun start =>
    r.firstExcludedDay.checked "Rechtlich bestimmter erster Tag außerhalb der geltenden Verordnungsfassung"
        [ordinanceSource] fun finish =>
      match firstAfterMonths start 60 with
      | some boundary => .all [
        .check "Das ausgewiesene Gebiet ist für einen positiven Zeitraum bestimmt" (before start finish),
        .check s!"Die festgelegte Dauer reicht höchstens bis zum Beginn des {dateText boundary}"
          (onOrBefore finish boundary)]
      | none => missing ordinanceSource "Fünfjahresgrenze ab rechtlich bestimmtem Geltungsbeginn"

def Designation.mandate (r : Designation) (asOf : Moment) : Guard := .all [
  .check "Landesverordnung und geprüftes Gebiet sind konkret bezeichnet" (!r.id.isEmpty && r.area.identified),
  .check "Das Gebiet liegt im Land der erlassenden Landesregierung" (r.issuingLand == r.area.land),
  r.issued.seen asOf "Die bezeichnete Verordnungsfassung wurde erlassen" [ordinanceSource],
  premise ordinanceSource "Der Erlass stützt sich für diesen Vorgang auf die gepinnte Ermächtigung" r.authorizedUnderPinnedVersion,
  premise ordinanceSource "Die zuständige Landesregierung hat gehandelt" r.enactedByStateGovernment,
  premise ordinanceSource "Die Bestimmung dieses Gebiets erfolgte durch Rechtsverordnung" r.enactedAsRegulation,
  premise reducedSource "Die ausreichende Versorgung mit Mietwohnungen zu angemessenen Bedingungen ist in diesem Gebiet besonders gefährdet"
    r.adequateSupplyAtReasonableTermsParticularlyAtRisk,
  r.durationAllowed]

def Designation.activeOn (r : Designation) (asOf : Moment) (day : Date) : Guard := .all [r.mandate asOf,
  premise reducedSource "Die bezeichnete Verordnungsfassung wurde wirksam verkündet und ist im geprüften Zeitraum rechtlich in Kraft"
    r.legallyInForceForThisPeriod,
  r.startsOn.checked "Geltungsbeginn derselben Verordnungsfassung" [ordinanceSource] fun start =>
    r.firstExcludedDay.checked "Erster nicht erfasster Tag derselben Verordnungsfassung" [ordinanceSource] fun finish =>
      .check s!"Der Tag {dateText day} fällt in die Geltungsdauer dieser Verordnung"
        (onOrBefore start day && before day finish)]

inductive AreaDesignation where
  | identified (regulation : Designation) (coversThisLocation : Evidence) (checkedAgainstOtherDesignations : Evidence)
  | demonstrablyNone (record : String) (verifiedNoApplicableRegulation : Evidence)
  | unknown | disputed
  deriving Repr

inductive CapReference where
  | demandReceipt (legallyApplicable : Evidence)
  | intendedIncrease (legallyApplicable : Evidence)
  | otherLegallyDeterminedDay (day : Date) (legallyApplicable : Evidence)
  | unknown | disputed
  deriving Repr

def CapReference.atDate (r : CapReference) (d : Demand) (s : Scope) (continued : Date → Guard) : Guard :=
  let valid := covered reducedSource "Der bezeichnete Stichtag ist für die Anwendung der örtlichen Verordnung in diesem Fall rechtlich maßgeblich"
  match r with
  | .demandReceipt verified => .all [valid verified,
      withTime d.received reducedSource "Zugangstag des konkreten Erhöhungsverlangens" (fun time => continued time.day)]
  | .intendedIncrease verified => .all [valid verified,d.proposedDay s reducedSource continued]
  | .otherLegallyDeterminedDay day verified => .all [valid verified,continued day]
  | .unknown => missing reducedSource "Rechtlich einschlägiger Stichtag der örtlichen Größenbegrenzung"
  | .disputed => premise reducedSource "Maßgeblicher Stichtag der örtlichen Größenbegrenzung ist streitig" .disputed

structure CapArea where
  lease : LeaseRef
  demand : String
  dwellingArea : Area
  dwellingHere : Evidence := .unknown
  designation : AreaDesignation := .unknown
  reference : CapReference := .unknown
  deriving Repr

def CapArea.bound (a : CapArea) (d : Demand) : Guard := .all [
  d.sameDemand a.lease a.demand reducedSource,
  .check "Gebiet der Wohnung ist konkret bezeichnet" a.dwellingArea.identified,
  premise reducedSource "Genau diese Mietwohnung liegt rechtlich im bezeichneten Gebiet" a.dwellingHere]

def CapArea.reducedOn (a : CapArea) (asOf : Moment) (day : Date) : Guard :=
  match a.designation with
    | .identified regulation covers checked =>
      let applicable := .all [regulation.activeOn asOf day,
        .check "Verordnung betrifft dasselbe Land und dieselbe Gemeinde"
          (a.dwellingArea.land == regulation.area.land && a.dwellingArea.municipality == regulation.area.municipality),
        (match regulation.area.identifiedPart, a.dwellingArea.identifiedPart with
         | some designated, some located => .check "Verordnung und Wohnung betreffen denselben bezeichneten Gemeindeteil"
           (designated == located)
         | _, _ => .top),
        premise reducedSource "Die Verordnung erfasst genau die Lage dieser Wohnung" covers]
      .any [applicable,
        .all [.deny (premise reducedSource "Der Verordnungsbestand für das Gebiet und den Tag ist abschließend geprüft" checked),
          missing reducedSource "Andere möglicherweise einschlägige Verordnung"]]
    | .demonstrablyNone record .yes =>
      if record.isEmpty then missing reducedSource "Beleg des negativ geprüften örtlichen Verordnungsbestands"
      else premise reducedSource s!"Laut {record} besteht für die Lage und den Tag keine einschlägige Verordnung" .no
    | .demonstrablyNone _ .disputed => premise reducedSource "Negativer Verordnungsbefund ist streitig" .disputed
    | .demonstrablyNone _ _ => missing reducedSource "Fehlen einer einschlägigen Verordnung ist für die Lage und den Tag festgestellt"
    | .unknown => missing reducedSource "Anwendbare Kappungsgrenzenverordnung für Ort und vorgesehenen Beginn"
    | .disputed => premise reducedSource "Anwendbare Kappungsgrenzenverordnung ist streitig" .disputed

def CapArea.reduced (a : CapArea) (d : Demand) (s : Scope) : Guard := .all [a.bound d,
  a.reference.atDate d s (a.reducedOn s.atTime)]

structure CapAccount where
  lease : LeaseRef
  demand : String
  ordinaryRentFirstDay : Datum Date := .unknown
  anchorDay : Datum Date := .unknown
  originalMonthlyCents : Datum Nat := .unknown
  currentMonthlyCents : Datum Nat := .unknown
  exemptIncreaseCents : Datum Nat := .unknown
  comparableMonthlyRentComponents : Evidence := .unknown
  correctHistoryAndAmounts : Evidence := .unknown
  deriving Repr

def CapAccount.baseSnapshot (a : CapAccount) (d : Demand) (s : Scope) : Guard := .all [
  d.sameDemand a.lease a.demand capSource,
  d.proposedDay s capSource fun requestedDay =>
    a.ordinaryRentFirstDay.checked "Erster Tag der rechtlich bestimmten Ausgangsmiete" [capSource] fun first =>
      a.anchorDay.checked "Bezugstag des Ausgangsbetrags" [capSource] fun chosen =>
        let lookback := requestedDay.subYearsClip 3
        let expected := if before lookback first then first else lookback
        .all [
          .check "Der Ausgangstag liegt seit Beginn der Mietzeit und höchstens drei Kalenderjahre vor der vorgesehenen Erhöhung"
            (chosen == expected && onOrBefore chosen requestedDay),
          (match openingTick first with
           | some tick => s.lease.during tick capSource
           | none => missing capSource "Erster Tag kann der Mietzeit zugeordnet werden")],
  premise capSource "Alle Geldbeträge messen dieselben rechtlich vergleichbaren monatlichen Mietbestandteile"
    a.comparableMonthlyRentComponents,
  premise capSource "Mietverlauf, Ausgangsbetrag und Erhöhungen nach §§ 559 bis 560 sind in dieser Dreijahresrechnung fachlich bestimmt"
    a.correctHistoryAndAmounts,
  a.originalMonthlyCents.checked "Centbetrag der Ausgangsmiete" [capSource] (fun _ => .top)]

def CapAccount.increase (a : CapAccount) (d : Demand) (read : Nat → Nat → Guard) : Guard :=
  a.currentMonthlyCents.checked "Centbetrag bisher unmittelbar vor der beantragten Erhöhung" [capSource] fun current =>
    d.requestedMonthlyCents.checked "Beantragte monatliche Centmiete" [consentSource] fun requested => .all [
      .check "Das Verlangen betrifft tatsächlich eine Erhöhung dieser Miethöhe" (current < requested),
      read current requested]

def withinCap (baseline requested exempt relief percentage : Nat) : Bool :=
  decide (100 * requested ≤ (100 + percentage) * baseline + 100 * (exempt + relief))

theorem withinCap_iff (baseline requested exempt relief percentage : Nat) :
    withinCap baseline requested exempt relief percentage = true ↔
      100 * requested ≤ (100 + percentage) * baseline + 100 * (exempt + relief) := by
  simp [withinCap]

def CapAccount.fits (a : CapAccount) (d : Demand) (s : Scope) (area : CapArea) (relief : Nat) : Guard := .all [
  a.baseSnapshot d s,
  a.increase d fun current requested =>
    a.originalMonthlyCents.checked "Ausgangsbetrag für die Kappungsgrenze" [capSource] fun baseline =>
      a.exemptIncreaseCents.checked "Ausgenommene Wirkung der Erhöhungen nach §§ 559 bis 560 in Cent" [capSource] fun exempt => .all [
        .check "Die bezeichneten ausgenommenen Bestandteile übersteigen die unmittelbar bisherige Miete nicht" (exempt ≤ current),
        let under := fun p => .check s!"Die verlangte Miete bleibt nach den bezeichneten Abzügen innerhalb von {p}%"
          (withinCap baseline requested exempt relief p)
        if (under 15).established then under 15
        else if (under 20).established false then under 20
        else .all [area.bound d,
          area.reference.atDate d s fun day =>
            let reduced := area.reducedOn s.atTime day
            .any [.all [reduced,under 15], .all [.deny reduced,under 20]]]]]

structure PublicBinding where
  lease : LeaseRef
  id : String
  expectedEndDay : Datum Date := .unknown
  appliesToThisDwelling : Evidence := .unknown
  bindingEndLegallyDetermined : Evidence := .unknown
  ended : Observation := .unknown
  deriving Repr

def PublicBinding.scope (b : PublicBinding) (s : Scope) (source : String) : Guard := .all [
  s.rentRules source,
  (if b.lease == s.lease.key then .check "Die konkrete öffentliche Bindung ist bezeichnet" !b.id.isEmpty
   else missing source "Die öffentliche Bindung ist diesem Mietobjekt zugeordnet"),
  premise source "Die bezeichnete Bindung betrifft die Miete dieses Objekts" b.appliesToThisDwelling,
  premise source "Wegfall der öffentlichen Bindung ist rechtlich auf den angegebenen Tag bestimmt"
    b.bindingEndLegallyDetermined]

structure StateCompensationLaw where
  land : Land
  citation : String
  applicableVersion : String
  governsThisDuty : Evidence := .unknown
  deriving Repr

def StateCompensationLaw.qualifies (law : StateCompensationLaw) (expected : Land) (source : String) : Guard := .all [
  .check "Landesvorschrift und maßgebliche Fassung sind für das Land der Mietwohnung bezeichnet"
    (law.land == expected && !law.citation.isEmpty && !law.applicableVersion.isEmpty),
  premise source "Die bezeichnete Landesvorschrift gilt in dieser Fassung für die konkrete Ausgleichspflicht"
    law.governsThisDuty]

inductive CompensationBasis where
  | federalAFWoG (legallyApplicable : Evidence)
  | stateMisallocationLaw (law : StateCompensationLaw) (withinSection558Paragraph4Sentence1 : Evidence)
  | promotionActAndStateLaw (law : StateCompensationLaw) (federalSections34To37Apply : Evidence)
  | unknown | disputed
  deriving Repr

def CompensationBasis.qualifies (c : CompensationBasis) (expected : Land) : Guard :=
  match c with
  | .federalAFWoG applied =>
    premise legacySource "Das bundesrechtliche AFWoG trägt die konkrete Ausgleichspflicht in der rechtlich einschlägigen Fassung" applied
  | .stateMisallocationLaw law withinSentence1 => .all [law.qualifies expected legacySource,
    premise legacySource "Das für diese Pflicht einschlägige Landesrecht fällt als Fehlsubventionsrecht unter § 558 Abs. 4 Satz 1 Nr. 1"
      withinSentence1]
  | .promotionActAndStateLaw law federalApplies => .all [law.qualifies expected promotionSource,
    premise promotionSource "Die bundesrechtlichen §§ 34 bis 37 WoFG bilden für genau diese Ausgleichspflicht die einschlägige Grundlage"
      federalApplies]
  | .unknown => missing reliefSource "Rechtsgrund der konkreten Ausgleichspflicht"
  | .disputed => premise reliefSource "Rechtsgrund der Ausgleichspflicht ist streitig" .disputed

private def CompensationBasis.bindLocation (c : CompensationBasis) (area : CapArea) (d : Demand) : Guard :=
  match c with
  | .stateMisallocationLaw .. | .promotionActAndStateLaw .. => area.bound d
  | _ => .top

structure CompensationRelease where
  binding : PublicBinding
  demand : String
  tenant : String
  basis : CompensationBasis
  previouslyBoundTenant : Evidence := .unknown
  ceasedBecauseOfEndOfBinding : Evidence := .unknown
  lastMonthlyCentsOwed : Datum Nat := .unknown
  legallyComparableToMonthlyRent : Evidence := .unknown
  /-- Nur der bei Überschreiten des letzten Ausgleichsbetrags auf den
      kappenfreien Teil entfallende, im Fall rechtlich zugeordnete Betrag. -/
  allocatedPartInMixedDemand : Datum Nat := .unknown
  deriving Repr

def CompensationRelease.cessation (r : CompensationRelease) (d : Demand) (s : Scope) (land : Land) : Guard := .all [
  d.sameDemand r.binding.lease r.demand reliefSource,
  r.binding.scope s reliefSource,
  .check "Eine Ausgleichspflicht des konkret betroffenen Mieters ist Gegenstand der Prüfung" (r.tenant == s.lease.key.tenant),
  r.basis.qualifies land,
  premise reliefSource "Genau dieser Mieter schuldete die konkrete Ausgleichszahlung" r.previouslyBoundTenant,
  premise reliefSource "Seine Verpflichtung ist gerade wegen des Wegfalls der Bindung erloschen" r.ceasedBecauseOfEndOfBinding,
  r.binding.ended.seen s.atTime "Wegfall der Bindung ist tatsächlich eingetreten" [reliefSource],
  r.binding.expectedEndDay.checked "Rechtlich maßgeblicher Tag des Bindungswegfalls" [reliefSource] fun endDay =>
    withTime r.binding.ended reliefSource "Der Bindungswegfall ist eingetreten" fun actual =>
      d.proposedDay s reliefSource fun proposed =>
        .check "Die Bindung entfällt am rechtlich zugeordneten Tag und spätestens mit Tagesbeginn der vorgesehenen Erhöhung"
          (actual.day == endDay && actual.noLaterThan ⟨proposed, 0⟩)]

def CompensationRelease.amount (r : CompensationRelease) (d : Demand) (a : CapAccount)
    (read : Nat → Nat → Guard) : Guard := .all [
  d.sameDemand a.lease a.demand amountSource,
  premise amountSource "Der zuletzt geschuldete Ausgleichsbetrag ist mit der monatlichen Mieterhöhung rechtlich vergleichbar"
    r.legallyComparableToMonthlyRent,
  r.lastMonthlyCentsOwed.checked "Zuletzt zu entrichtender monatlicher Ausgleichsbetrag in Cent" [amountSource] fun last =>
    a.increase d fun current requested => read (requested - current) last]

inductive ReliefReview where
  | release (record : CompensationRelease)
  | explicitlyAbsent (lease : LeaseRef) (demand : String) (verifiedNoApplicableRelease : Evidence)
  | unknown | disputed
  deriving Repr

def ReliefReview.exceptionFits (review : ReliefReview) (d : Demand) (s : Scope) (a : CapAccount) (area : CapArea) : Guard :=
  match review with
  | .release r => .all [r.cessation d s area.dwellingArea.land, r.basis.bindLocation area d,
    r.amount d a fun increase last =>
      if increase ≤ last then .check "Die ganze Erhöhung wird vom zuletzt geschuldeten Ausgleichsbetrag gedeckt" true
      else .all [a.fits d s area last,
        r.allocatedPartInMixedDemand.checked "Bei gemischtem Verlangen gesondert beurteilter kappenfreier Erhöhungsanteil"
            [amountSource] fun excused => .all [
          .check "Kappenfreier Anteil überschreitet weder den letzten Ausgleichsbetrag noch die konkrete Erhöhung"
            (0 < excused && excused ≤ last && excused ≤ increase),
          a.fits d s area excused]]]
  | .explicitlyAbsent lease demand .yes => .all [d.sameDemand lease demand reliefSource,
    premise reliefSource "Bei diesem Verlangen liegt kein die Ausnahme auslösender Wegfall der Ausgleichspflicht vor" .no]
  | .explicitlyAbsent _ _ .disputed => premise reliefSource "Negativer Befund über den Wegfall der Ausgleichspflicht ist streitig" .disputed
  | .explicitlyAbsent .. => missing reliefSource "Ausnahmeprüfung zum rechtlich erheblichen Wegfall der Ausgleichspflicht"
  | .unknown => missing reliefSource "Auf diese Mieterhöhung anwendbare Ausnahme von der Kappungsgrenze"
  | .disputed => premise reliefSource "Ausnahme von der Kappungsgrenze ist streitig" .disputed

def CapAccount.requirement (a : CapAccount) (d : Demand) (s : Scope) (area : CapArea) (relief : ReliefReview) : Guard :=
  .any [a.fits d s area 0, relief.exceptionFits d s a area]

structure InformationDemand where
  binding : PublicBinding
  id : String
  landlord : String
  tenant : String
  received : Observation := .unknown
  legallyReceivedAsThisRequest : Evidence := .unknown
  asksAboutDutyAndAmount : Evidence := .unknown
  calendar : CalendarPolicy := .unknown
  deriving Repr

def InformationDemand.permitted (i : InformationDemand) (s : Scope) : Guard := .all [i.binding.scope s informationSource,
  .check "Auskunftsverlangen betrifft genau Vermieter und Mieter dieses Mietverhältnisses"
    (!i.id.isEmpty && i.landlord == s.lease.key.landlord && i.tenant == s.lease.key.tenant),
  premise informationSource "Die Auskunft betrifft sowohl die Ausgleichspflicht als auch ihre Höhe"
    i.asksAboutDutyAndAmount,
  i.received.seen s.atTime "Das Auskunftsverlangen ging dem konkret bezeichneten Mieter zu" [informationSource],
  premise informationSource "Der Zugang betrifft rechtlich genau dieses Auskunftsverlangen"
    i.legallyReceivedAsThisRequest,
  s.during i.received informationSource,
  withTime i.received informationSource "Zugang des Auskunftsverlangens" fun received =>
    i.binding.expectedEndDay.checked "Tag des Wegfalls der öffentlichen Bindung" [informationSource] fun endDay =>
      let earliest := endDay.subMonthsClip 4
      .check s!"Auskunft wurde der festgelegten Bindung bezogen frühestens ab {dateText earliest} verlangt"
        (onOrBefore earliest received.day)]

def InformationDemand.responseWindow (i : InformationDemand) : Option DeadlineWindow := do
  let start ← i.received.when?
  let raw ← (Deadlines.periodEnd start.day .event (.months 1)).toOption
  return ⟨raw,i.calendar⟩

structure InformationResponse where
  binding : String
  demand : String
  lease : LeaseRef
  tenant : String
  landlord : String
  received : Observation := .unknown
  legallyReceivedAsThisResponse : Evidence := .unknown
  answersBothQuestionsForThisDemand : Evidence := .unknown
  deriving Repr

def InformationResponse.timely (r : InformationResponse) (i : InformationDemand) (s : Scope) : Guard := .all [
  i.permitted s,
  .check "Antwort gehört zu derselben Bindung, demselben Auskunftsverlangen und zugehörigen Vertragspartnern"
    (r.binding == i.binding.id && r.demand == i.id && r.lease == i.binding.lease &&
      r.tenant == i.tenant && r.landlord == i.landlord),
  r.received.seen s.atTime "Auskunft ging dem konkret bezeichneten Vermieter zu" [informationSource],
  premise informationSource "Zugang der bezeichneten Auskunft ist rechtlich zugeordnet" r.legallyReceivedAsThisResponse,
  premise informationSource "Die konkrete Auskunft beantwortet die Fragen zur Ausgleichspflicht und ihrer Höhe"
    r.answersBothQuestionsForThisDemand,
  withTime r.received informationSource "Zugang der Auskunft" fun reply =>
    withTime i.received informationSource "Vorheriger Zugang des Auskunftsverlangens" fun asked => .all [
      .check "Die Auskunft ging seit Zugang des Verlangens zu" (asked.noLaterThan reply),
      (match i.responseWindow with
       | some window => window.timely reply informationSource
       | none => missing informationSource "Einmonatsfrist seit Zugang des Auskunftsverlangens")]]

inductive OtherFundingKind where
  | costAssumptionWithoutGrant | subsidizedLoan | continuingSubsidyOrLoan | equivalentFunding
  deriving Repr

inductive Contribution where
  | grantParagraphOne (allocatedCents : Datum Nat)
  | otherUnderSection559a (kind : OtherFundingKind) (annualDeductionCents : Datum Nat)
  deriving Repr

structure FundingPosition where
  lease : LeaseRef
  id : String
  qualifiesAndIsAllocatedToThisDwelling : Evidence := .unknown
  contribution : Contribution
  deriving Repr

/-- Hundredths of a cent per year. The grant's 8% stays exact through
    the comparison of the proposed monthly amount. -/
def FundingPosition.annualDeductionSubcents (p : FundingPosition) : Option Nat :=
  match p.contribution with
  | .grantParagraphOne allocated => allocated.value?.map (8 * ·)
  | .otherUnderSection559a _ annual => annual.value?.map (100 * ·)

def FundingPosition.applicable (p : FundingPosition) (d : Demand) : Guard :=
  if p.lease != d.base.lease || p.id.isEmpty then
    missing fundsSource "Genau dieser Wohnung zugeordnete Position zu Drittmitteln"
  else .all [
    premise fundsSource "Die bezeichnete Position ist rechtlich als Drittmittel nach § 559a eingeordnet und dieser Wohnung zugeteilt"
      p.qualifiesAndIsAllocatedToThisDwelling,
    (match p.contribution with
     | .grantParagraphOne allocated => allocated.checked "Dieser Wohnung zugeteilter Zuschuss nach § 559a Abs. 1 in Cent"
        [grantSource] (fun x => .check "Ein tatsächlicher Zuschuss ist mit positivem Betrag festgestellt" (0 < x))
     | .otherUnderSection559a kind amount => amount.checked
        s!"Rechtlich ermittelter Jahresabzug für die bezeichnete Position ({repr kind}) in Cent" [fundsSource] (fun _ => .top))]

structure FundingReview where
  lease : LeaseRef
  demand : String
  positions : List FundingPosition := []
  completeReviewForThisDwelling : Evidence := .unknown
  deriving Repr

def FundingReview.determined (f : FundingReview) (d : Demand) : Guard := .all [
  d.sameDemand f.lease f.demand fundsSource,
  covered fundsSource "Rechtliche Prüfung der Drittmittel ist für diese Wohnung vollständig und ohne doppelte Anrechnung"
    f.completeReviewForThisDwelling,
  .check "Die erfassten Förderpositionen haben eindeutige Kennungen"
    ((f.positions.map (·.id)).eraseDups.length == f.positions.length),
  .all (f.positions.map (·.applicable d))]

def FundingReview.deductionSubcents (f : FundingReview) (d : Demand) : Option Nat :=
  if f.determined d |>.established then
    (f.positions.mapM FundingPosition.annualDeductionSubcents).map (·.sum)
  else none

def withinMarket (requestedMonthly comparableMonthly annualDeductionSubcents : Nat) : Bool :=
  decide (1200 * requestedMonthly + annualDeductionSubcents ≤ 1200 * comparableMonthly)

theorem unreduced_comparison_is_necessary {requested comparable reduction : Nat}
    (result : withinMarket requested comparable reduction = true) : requested ≤ comparable := by
  have comparison : 1200 * requested + reduction ≤ 1200 * comparable := of_decide_eq_true result
  omega

def MarketAssessment.fits (m : MarketAssessment) (d : Demand) (f : FundingReview) : Guard := .all [m.determined d,
  premise consentSource "Verlangte Miete und Vergleichsmiete messen dieselben Mietbestandteile" d.rentComponentsComparableToMarket,
  d.requestedMonthlyCents.checked "Beantragte monatliche Mietforderung in Cent" [consentSource] fun requested =>
    m.comparableMonthlyCents.checked "Ortsübliche Vergleichsmiete als monatlicher Centbetrag" [marketSource] fun comparable =>
      .all [.check "Die verlangte Miete überschreitet die ortsübliche Vergleichsmiete selbst nicht" (requested ≤ comparable),
        f.determined d,
        (match f.deductionSubcents d with
         | some reduction => .check s!"Der beantragte Jahresbetrag lässt einen Abzug von {reduction} Hundertstelcent jährlich zu"
             (withinMarket requested comparable reduction)
         | none => missing fundsSource "Bezifferter Abzug von jahresbezogenen Drittmitteln")]]

structure Review where
  demand : Demand
  history : RentHistory
  market : MarketAssessment
  area : CapArea
  amounts : CapAccount
  relief : ReliefReview := .unknown
  funds : FundingReview
  deriving Repr

def Review.materialConsent (r : Review) (s : Scope) : Guard := .all [
  r.demand.permittedRoute s,
  r.history.satisfies r.demand s .unchangedAtProposedStart,
  r.history.satisfies r.demand s .mayDemandAtReceipt,
  (if r.area.dwellingHere == .yes && r.market.apartmentInThisArea == .yes &&
      (r.area.dwellingArea.land != r.market.location.land || r.area.dwellingArea.municipality != r.market.location.municipality) then
    premise reducedSource "Für dieselbe Mietwohnung sind verschiedene Gemeinden oder Länder belegt" .disputed
   else .top),
  r.market.fits r.demand r.funds,
  r.amounts.increase r.demand (fun _ _ => .top),
  r.amounts.requirement r.demand s r.area r.relief]

def ComparableRent.findings (p : ComparableRent) (d : Demand) (m : MarketAssessment) : List (Branch String) :=
  let subject := d.subject ++ " · " ++ p.id
  let when := openingTick m.asOf
  [issue "558-comparable-observation-admissible" [marketSource] subject
    "Diese Wohnraummiete gehört nach den geprüften Merkmalen zum zulässigen Vergleichsbestand."
    (.all [m.bound d,p.eligible m.lease m.location m.asOf]) when,
   issue "558-fixed-comparison-rent-excluded" [restrictedSource] subject
    "Die betreffende Vergleichsmiete bleibt wegen preisbindender Festlegung außer Betracht."
    (.all [m.bound d, if p.relevantLease == m.lease && !p.id.isEmpty then p.restricted
      else missing restrictedSource "Ausgeschlossener Vergleichsbestand für genau diese Bewertung"]) when]

def Designation.finding (r : Designation) (asOf : Moment) : Branch String :=
  issue "558-state-government-mandate" [ordinanceSource] (r.id ++ " · " ++ r.area.label)
    "Der bezeichnete Verordnungszweig hält die geprüften Gebiets-, Zuständigkeits- und Dauermerkmale der Ermächtigung ein."
    (r.mandate asOf) (r.issued.when?.bind Moment.tick?)

def CompensationRelease.findings (r : CompensationRelease) (d : Demand) (s : Scope)
    (a : CapAccount) (area : CapArea) : List (Branch String) :=
  let released := Guard.all [r.cessation d s area.dwellingArea.land, r.basis.bindLocation area d]
  let when := r.binding.ended.when?.bind Moment.tick?
  let subject := d.subject ++ " · " ++ r.binding.id
  [issue "558-legacy-compensation-ceased-because-of-binding" [legacySource] subject
    "Die Ausgleichspflicht nach dem geprüften Fehlsubventionsrecht ist infolge des Bindungswegfalls erloschen."
    (.all [released, match r.basis with | .federalAFWoG .. | .stateMisallocationLaw .. => .top | _ => .bottom]) when,
   issue "558-wofg-compensation-ceased-because-of-rent-binding" [promotionSource] subject
    "Die Ausgleichspflicht nach §§ 34 bis 37 WoFG und landesrechtlicher Regelung ist wegen Wegfalls der Mietbindung erloschen."
    (.all [released, match r.basis with | .promotionActAndStateLaw .. => .top | _ => .bottom]) when,
   issue "558-compensation-exception-fits" [reliefSource,amountSource] subject
    "Die gesetzliche Ausnahme trägt die Erhöhung im ausgewiesenen, auf den letztgeschuldeten Ausgleichsbetrag begrenzten Umfang."
    ((ReliefReview.release r).exceptionFits d s a area) when]

def InformationDemand.findings (i : InformationDemand) (s : Scope) (response : Option InformationResponse := none) :
    List (Branch String) :=
  let permitted := i.permitted s
  let subject := i.binding.lease.subject ++ " · " ++ i.id
  let start := i.received.when?.bind Moment.tick?
  let raw := i.responseWindow.map (fun window => dateText window.raw.lastDay)
  [issue "558-landlord-may-demand-compensation-information" [informationSource] subject
    (match raw with
     | some day => s!"Der Vermieter kann Auskunft über Zahlungspflicht und Höhe innerhalb eines Monats verlangen. Unverschobener letzter Tag ist der {day}."
     | none => "Der Vermieter kann Auskunft über Zahlungspflicht und Höhe innerhalb eines Monats verlangen.") permitted start] ++
  (match response with
   | some reply => [issue "558-information-response-within-one-month" [informationSource] subject
      "Die Auskunft über Zahlungspflicht und Höhe ist innerhalb des berechneten Monats zugegangen."
      (reply.timely i s) (reply.received.when?.bind Moment.tick?)]
   | none => [])

def FundingReview.findings (f : FundingReview) (d : Demand) : List (Branch String) :=
  let time := d.received.when?.bind Moment.tick?
  [issue "558-deduct-annual-third-party-funds" [fundsSource] d.subject
    (match f.deductionSubcents d with
     | some annual => s!"Der Jahresbetrag der Vergleichsmiete wird um {annual} Hundertstelcent vermindert."
     | none => "Der jährliche Drittmittelabzug setzt bezifferte und rechtlich einschlägige Förderpositionen voraus.")
    (f.determined d) time] ++
  (f.positions.filterMap fun position =>
    match position.contribution with
    | .grantParagraphOne _ => some (issue "558-deduct-eight-percent-of-grant" [grantSource]
        (d.subject ++ " · " ++ position.id) "Von diesem zugeteilten Zuschuss zählen jährlich acht Prozent zum Abzug."
        (position.applicable d) time)
    | .otherUnderSection559a .. => none)

def Review.findings (r : Review) (s : Scope) : List (Branch String) :=
  let d := r.demand
  let subject := d.subject
  let when := d.received.when?.bind Moment.tick?
  [issue "558-material-consent-demand" [consentSource] subject
    "Der Vermieter kann zu dem bezeichneten Betrag Zustimmung nach den geprüften Voraussetzungen des § 558 verlangen."
    (r.materialConsent s) when,
   issue "558-unchanged-for-fifteen-months-at-proposed-start" [unchangedSource] subject
    "Die maßgebliche Miete ist bis zum vorgesehenen Beginn seit mindestens fünfzehn Monaten unverändert."
    (.all [d.delivered s,r.history.satisfies d s .unchangedAtProposedStart]) (d.intendedStart.value?.bind openingTick),
   issue "558-request-earliest-a-year-after-last-relevant-increase" [waitSource] subject
    "Der Zugang des Erhöhungsverlangens wahrt den Mindestabstand von einem Jahr."
    (.all [d.delivered s,r.history.satisfies d s .mayDemandAtReceipt]) when,
   issue "558-comparison-market-ceiling" [marketSource,fundsSource] subject
    "Das Erhöhungsverlangen hält die ermittelte ortsübliche Vergleichsmiete mit dem jährlichen Drittmittelabzug ein."
    (.all [d.delivered s,r.market.fits d r.funds]) when,
   issue "558-ordinary-or-reduced-cap" [capSource] subject
    "Die bezifferte Erhöhung liegt innerhalb der für die Dreijahresrechnung maßgeblichen gesetzlichen Prozentgrenze."
    (.all [d.delivered s,r.amounts.fits d s r.area 0]) when,
   issue "558-reduced-cap-applies" [reducedSource] subject
    "Im geprüften Gebiet und zum rechtlich maßgeblichen Stichtag beträgt die Kappungsgrenze fünfzehn Prozent."
    (.all [d.delivered s,r.area.reduced d s]) when] ++
  (r.history.changes.map fun c =>
    issue "558-disregard-increase-under-sections-559-to-560" [ignoreSource] (subject ++ " · " ++ c.id)
      "Die bezeichnete Erhöhung nach §§ 559 bis 560 bleibt bei diesen Mindestzeiträumen unberücksichtigt."
      (.all [d.delivered s,c.withinException s]) (c.startsOn.value?.bind openingTick)) ++
  (match r.market.basis with
   | .evaluatedObservations rows => rows.flatMap (fun x => x.findings d r.market)
   | _ => []) ++
  (match r.area.designation with
   | .identified ordinance .. => [ordinance.finding s.atTime]
   | _ => []) ++
  (match r.relief with
   | .release rec => rec.findings d s r.amounts r.area
   | _ => []) ++
  r.funds.findings d

def protectedFinding (c : ProtectedRentClause) (s : Scope) : Branch String :=
  issue "558-adverse-departure-is-ineffective" [protectionSource] (c.agreement.lease.subject ++ " · " ++ c.agreement.id)
    "Die zum Nachteil des Mieters von § 558 abweichende Abrede ist unwirksam."
    (c.ineffectiveUnder s protectionSource) s.atTime.tick?

namespace Examples

open Std.Time
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

private def day (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Date := PlainDate.ofYearMonthDayClip y m d
private def moment (y : Year.Offset) (m : Month.Ordinal) (d : Day.Ordinal) : Moment := ⟨day y m d,0⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def key : LeaseRef := ⟨"Vertrag R558","Wohnung W22","Amira","Yildiz"⟩
private def evaluation := moment 2027 8 5
private def lease : LeaseObligationsAndRentReduction.LeaseContext := ⟨key,
  ⟨"Wohnraummietvertrag",tick (moment 2021 12 3),.yes⟩,
  ⟨tick (moment 2022 1 1),none,tick evaluation,.yes⟩,tick evaluation,.residential,.yes,.yes,.yes⟩
private def scope : Scope :=
  ⟨⟨lease,tick evaluation,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩,⟨none,.yes⟩⟩,evaluation,.expresslyExcluded⟩
private def base : UnilateralDemand := ⟨key,"Zustimmung Z3",key.landlord,key.tenant,
  .occurred (moment 2027 2 28),.yes,.comparativeRent558,.unknown,.no,.no⟩
private def demand : Demand := ⟨base,.occurred (moment 2027 3 1),.yes,.found (day 2027 6 1),.found 118000,.yes⟩
private def ordinaryChange : ClockChange :=
  ⟨key,"Letzte allgemeine Änderung",.occurred (moment 2026 2 12),.found (day 2026 3 1),.yes,.earlierRelevantIncrease⟩
private def newerIncrease : ClockChange := ⟨key,"Neue Erhöhung bei Betriebskosten",.occurred (moment 2027 2 23),
  .found (day 2027 5 1),.yes,.disregardUnder559Through560 .operatingCosts560 .yes⟩
private def laterKnownIncrease : ClockChange := {newerIncrease with knownSince := .occurred (moment 2027 4 15)}
private def history : RentHistory :=
  ⟨key,base.id,.found (day 2022 1 1),.yes,[ordinaryChange],.yes,.yes⟩
private def place : Area := ⟨.sachsen,"Fiktivstadt",some "Mitte"⟩
private def localTest : ComparableRent := ⟨key,"Vergleich V4",⟨.sachsen,"Fiktivstadt"⟩,.no,
  ⟨.yes,.yes,.yes,.yes,.yes,.yes,.yes⟩,.yes,.yes,.no,.no,.found (day 2021 3 1),.agreed,.found 120000⟩
private def market : MarketAssessment :=
  ⟨key,base.id,place,day 2027 3 1,.yes,.yes,.yes,.found 120000,.yes,.evaluatedObservations [localTest]⟩
private def area : CapArea :=
  ⟨key,base.id,place,.yes,.demonstrablyNone "Fiktiver amtlicher Gebietsbestand" .yes,.demandReceipt .yes⟩
private def regulation : Designation := ⟨"Fiktive Kappungsgrenzenverordnung V2",place,.sachsen,
  .occurred (moment 2024 11 30),.yes,.yes,.yes,.yes,.found (day 2025 1 1),.found (day 2030 1 1),.yes⟩
private def tightArea : CapArea := {area with designation := .identified regulation .yes .yes}
private def unconfirmedArea : CapArea := {tightArea with
  designation := .identified {regulation with legallyInForceForThisPeriod := .unknown} .yes .yes}
private def anotherDistrict : CapArea := {tightArea with dwellingArea := {place with identifiedPart := some "Nord"}}
private def account : CapAccount := ⟨key,base.id,.found (day 2022 1 1),.found (day 2024 6 1),
  .found 100000,.found 110000,.found 0,.yes,.yes⟩
private def funds : FundingReview := ⟨key,base.id,[],.yes⟩
private def financed : FundingReview := ⟨key,base.id,
  [⟨key,"Zuschuss F7",.yes,.grantParagraphOne (.found 120000)⟩,
   ⟨key,"Zinsvorteil D7",.yes,.otherUnderSection559a .subsidizedLoan (.found 1200)⟩],.yes⟩
private def binding : PublicBinding := ⟨key,"Bezeichnete öffentliche Bindung",.found (day 2027 5 1),.yes,.yes,
  .occurred (moment 2027 5 1)⟩
private def legacy : CompensationRelease := ⟨binding,base.id,key.tenant,
  .federalAFWoG .yes,.yes,.yes,.found 15000,.yes,.unknown⟩
private def stateLaw : StateCompensationLaw := ⟨.sachsen,"Fiktive Landesvorschrift zur Ausgleichszahlung","Fiktive Fassung 1",.yes⟩
private def promotion := {legacy with basis := .promotionActAndStateLaw stateLaw .yes}
private def missingStateLaw := {promotion with
  basis := .promotionActAndStateLaw {stateLaw with governsThisDuty := .unknown} .yes}
private def info : InformationDemand := ⟨binding,"Auskunftsverlangen I2",key.landlord,key.tenant,
  .occurred (moment 2027 1 1),.yes,.yes,.unadjusted .yes⟩
private def response : InformationResponse := ⟨binding.id,info.id,key,key.tenant,key.landlord,
  .occurred (moment 2027 2 1),.yes,.yes⟩
private def adverse : ProtectedRentClause := ⟨⟨key,"Ausschluss der Kappungsgrenze",key.landlord,key.tenant,
  "§ 558 Kappungsgrenze",.occurred (moment 2024 3 1),.yes⟩,.yes⟩

private def regular : Review := ⟨demand,history,market,area,account,.explicitlyAbsent key base.id .yes,funds⟩
private def bigIncrease : Review := {regular with
  demand := {demand with requestedMonthlyCents := .found 128000},
  market := {market with comparableMonthlyCents := .found 140000,basis := .identifiedLocalIndex "Fiktive geprüfte Tabelle" .yes},
  amounts := {account with currentMonthlyCents := .found 113000},relief := .release legacy}
private def endsAtStart (second : Fin 86400) : CompensationRelease := {legacy with binding := {binding with
  expectedEndDay := .found (day 2027 6 1), ended := .occurred ⟨day 2027 6 1, second⟩}}
private def requested (r : Review) (cents : Nat) : Review :=
  {r with demand := {r.demand with requestedMonthlyCents := .found cents}}
private def withRow (m : MarketAssessment) (row : ComparableRent) : MarketAssessment :=
  {m with basis := .evaluatedObservations [row]}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

theorem distinct_calendar_gates_both_matter_for_a_consent_demand :
    (regular.materialConsent scope).established = true ∧
    let soon := {demand with received := .occurred (moment 2027 2 28)}
    (history.satisfies soon scope .mayDemandAtReceipt).established false = true ∧
    (history.satisfies soon scope .unchangedAtProposedStart).established = true ∧
    let early := {demand with intendedStart := .found (day 2027 5 31)}
    (history.satisfies early scope .mayDemandAtReceipt).established = true ∧
    (history.satisfies early scope .unchangedAtProposedStart).established false = true ∧
    openGuard ({history with completeThroughProposedStart := .no}.satisfies demand scope .unchangedAtProposedStart) := by decide

theorem operating_cost_increase_does_not_restart_the_clocks :
    (newerIncrease.withinException scope).established = true ∧
    ({history with changes := [ordinaryChange,newerIncrease]}.satisfies demand scope .unchangedAtProposedStart).established = true ∧
    let ordinary := {newerIncrease with category := .earlierRelevantIncrease}
    ({history with changes := [ordinaryChange,ordinary]}.satisfies demand scope .unchangedAtProposedStart).established false = true := by decide

theorem history_uses_the_date_for_the_specific_clock :
    let ordinary := {laterKnownIncrease with category := .earlierRelevantIncrease}
    let afterBoth := {ordinary with startsOn := .found (day 2027 7 1), knownSince := .unknown}
    let uncertain := {ordinary with fixedOrLegallyEffectiveForThisLease := .unknown}
    let notEffective := {ordinary with fixedOrLegallyEffectiveForThisLease := .no}
    let amended := fun change => {history with changes := [ordinaryChange, change]}
    ((amended laterKnownIncrease).satisfies demand scope .unchangedAtProposedStart).established = true ∧
    ((amended ordinary).satisfies demand scope .mayDemandAtReceipt).established = true ∧
    ((amended ordinary).satisfies demand scope .unchangedAtProposedStart).established false = true ∧
    ((amended afterBoth).satisfies demand scope .unchangedAtProposedStart).established = true ∧
    openGuard ((amended uncertain).satisfies demand scope .unchangedAtProposedStart) ∧
    ((amended notEffective).satisfies demand scope .unchangedAtProposedStart).established = true := by decide

theorem market_filter_checks_six_years_price_regulation_and_quality :
    (localTest.eligible key place market.asOf).established = true ∧
    ({localTest with settledOrChangedOn := .found (day 2021 2 28)}.eligible key place market.asOf).established false = true ∧
    ({localTest with kind := .changed .yes}.eligible key place market.asOf).established false = true ∧
    ({localTest with fixedByStatute := .yes}.restricted).established = true ∧
    ({localTest with fixedWithFundingCommitment := .yes}.eligible key place market.asOf).established false = true ∧
    openGuard ({localTest with assessedFeatures := {localTest.assessedFeatures with energyCondition := .unknown}}.eligible key place market.asOf) ∧
    openGuard ({localTest with municipality := ⟨.sachsen,"Nachbarstadt"⟩, comparableMunicipality := .unknown}.eligible key place market.asOf) := by decide

theorem valid_regulation_and_actual_date_change_the_cap :
    (regulation.mandate evaluation).established = true ∧
    (account.fits demand scope area 0).established = true ∧
    (account.fits demand scope tightArea 0).established false = true ∧
    (anotherDistrict.reduced demand scope).established false = true ∧
    (account.fits demand scope anotherDistrict 0).established = true ∧
    (regulation.activeOn evaluation (day 2030 1 1)).established false = true ∧
    ({regulation with firstExcludedDay := .found (day 2030 1 2)}.mandate evaluation).established false = true ∧
    ({regulation with issuingLand := .berlin}.mandate evaluation).established false = true ∧
    openGuard (account.fits demand scope unconfirmedArea 0) ∧
    openGuard (account.fits demand scope {area with reference := .unknown} 0) ∧
    openGuard (account.fits demand scope {area with designation := .demonstrablyNone "Nicht bestätigte Kontrolle" .no} 0) ∧
    (account.fits {demand with requestedMonthlyCents := .found 115000} scope {area with designation := .unknown} 0).established = true ∧
    ({account with exemptIncreaseCents := .found 4000}.fits demand scope tightArea 0).established = true := by decide

theorem capped_request_requires_the_same_rental_record :
    openGuard ({account with demand := "Fremdes Verlangen"}.fits demand scope area 0) ∧
    (account.fits demand scope {area with dwellingHere := .no} 0).established = false ∧
    (regular.materialConsent {scope with residential := {scope.residential with
      lease := {lease with kind := .nonResidentialRooms}}}).established false = true := by decide

theorem compensation_release_is_causal_state_bound_and_amount_limited :
    let foreign := {promotion with basis := .promotionActAndStateLaw {stateLaw with land := .berlin} .yes}
    let stateOnly := {legacy with basis := .stateMisallocationLaw stateLaw .yes}
    let missingFederalBasis := {promotion with basis := .promotionActAndStateLaw stateLaw .unknown}
    let shared := {legacy with lastMonthlyCentsOwed := .found 5000, allocatedPartInMixedDemand := .found 4000}
    (bigIncrease.amounts.fits bigIncrease.demand scope area 0).established false = true ∧
    (bigIncrease.materialConsent scope).established = true ∧
    ({bigIncrease with relief := .release promotion}.materialConsent scope).established = true ∧
    ({bigIncrease with relief := .release stateOnly}.materialConsent scope).established = true ∧
    openGuard ({bigIncrease with relief := .release missingStateLaw}.materialConsent scope) ∧
    openGuard ({bigIncrease with relief := .release missingFederalBasis}.materialConsent scope) ∧
    ({bigIncrease with relief := .release foreign}.materialConsent scope).established false = true ∧
    ({bigIncrease with relief := .release (endsAtStart 0)}.materialConsent scope).established = true ∧
    ({bigIncrease with relief := .release (endsAtStart 43200)}.materialConsent scope).established false = true ∧
    ({bigIncrease with relief := .release {legacy with ceasedBecauseOfEndOfBinding := .no}}.materialConsent scope).established false = true ∧
    ({bigIncrease with relief := .release {legacy with lastMonthlyCentsOwed := .found 1000}}.materialConsent scope).established false = true ∧
    openGuard ((requested bigIncrease 128001).materialConsent scope) ∧
    ({requested bigIncrease 123000 with relief := .release shared}.materialConsent scope).established = true := by decide

theorem compensation_information_can_be_requested_at_four_month_boundary :
    (info.permitted scope).established = true ∧
    ({info with received := .occurred (moment 2026 12 31)}.permitted scope).established false = true ∧
    (info.responseWindow.map (fun window => dateText window.raw.lastDay) = some "2027-02-01") ∧
    (response.timely info scope).established = true ∧
    ({response with received := .occurred (moment 2027 2 2)}.timely info scope).established false = true ∧
    openGuard ({response with received := .unknown}.timely info scope) ∧
    ({response with landlord := "Andere Person"}.timely info scope).established false = true := by decide

theorem eight_percent_is_deducted_annually_and_other_annual_positions_are_added :
    let pending := {funds with completeReviewForThisDwelling := .unknown}
    financed.deductionSubcents demand = some 1080000 ∧
    ({requested regular 119100 with funds := financed}.materialConsent scope).established = true ∧
    ({requested regular 119101 with funds := financed}.materialConsent scope).established false = true ∧
    openGuard ({regular with funds := pending}.materialConsent scope) ∧
    ({requested regular 120001 with funds := pending}.materialConsent scope).established false = true := by decide

theorem protection_only_invalidates_the_proven_adverse_departure :
    (protectedFinding adverse scope).supported = true ∧
    (protectedFinding {adverse with harmsTenantByDepartingFromThisProvision := .no} scope).guard.established false = true ∧
    openGuard (protectedFinding {adverse with harmsTenantByDepartingFromThisProvision := .unknown} scope).guard := by decide

private def sample (id description : String) (findings : List (Branch String)) : PackageCase :=
  {id,description,findings,asOf := evaluation.tick?,
   issues := ["Zivilkalenderprofil mit ausdrücklich tagesbeginnbezogenen Miethöhen. Markt-, Anerkennungs- und Landesrechtsbewertungen sind ausgewiesene Fallannahmen.",
    "Die Zustimmung, die Begründung nach § 558a, der Zahlungsbeginn und die persönliche Durchsetzbarkeit nach § 558b werden gesondert beurteilt."]}

def cases : List PackageCase := [
  sample "RCR-558-REGULAER" "Reguläres Wohnraummietverhältnis, Verlangen am Jahresstichtag und Eintritt nach fünfzehn Monaten."
    (regular.findings scope),
  sample "RCR-558-VERLANGEN-ZU-FRUEH" "Zugang einen Tag vor dem Jahresstichtag. Der für Juni vorgesehene Eintritt wahrt trotzdem die fünfzehn Monate."
    ({regular with demand := {demand with received := .occurred (moment 2027 2 28)}}.findings scope),
  sample "RCR-558-WIRKUNGSBEGINN-ZU-FRUEH" "Zugang am Jahresstichtag. Am vorgesehenen Eintrittstag fehlen noch fünfzehn Monate."
    ({regular with demand := {demand with intendedStart := .found (day 2027 5 31)}}.findings scope),
  sample "RCR-558-BETRIEBSKOSTEN" "Eine spätere Betriebskostenerhöhung ist bestätigt und für beide Mindestzeiträume gesetzlich ausgenommen."
    ({regular with history := {history with changes := [ordinaryChange,newerIncrease]}}.findings scope),
  sample "RCR-558-ZWISCHEN-ZUGANG-UND-WIRKUNGSBEGINN"
    "Nach Zugang wird eine sonstige Erhöhung für die Zeit vor dem vorgesehenen Beginn rechtsverbindlich festgelegt. Der Jahresabstand am Zugangstag bleibt gewahrt."
    ({regular with history := {history with changes := [ordinaryChange,{laterKnownIncrease with category := .earlierRelevantIncrease}]}}.findings scope),
  sample "RCR-558-NACH-ZUGANG-BEKANNTE-BETRIEBSKOSTEN"
    "Die Betriebskostenerhöhung wird erst nach Zugang verbindlich. Ihre Wirkung bleibt für den Fünfzehnmonatszeitraum außer Betracht."
    ({regular with history := {history with changes := [ordinaryChange,laterKnownIncrease]}}.findings scope),
  sample "RCR-558-HISTORIE-OFFEN" "Für den Zeitraum nach Zugang kann keine abschließende Aussage zum Mietverlauf gemacht werden."
    ({regular with history := {history with completeThroughProposedStart := .no}}.findings scope),
  sample "RCR-558-ALTE-VERGLEICHSMIETE" "Das bezifferte Vergleichsentgelt wurde einen Tag vor dem Anfang des Sechsjahresfensters vereinbart."
    ({regular with market := withRow market {localTest with settledOrChangedOn := .found (day 2021 2 28)}}.findings scope),
  sample "RCR-558-VERGLEICHSMIETE-NUR-DURCH-560" "Das Vergleichsentgelt änderte sich nur aufgrund von § 560."
    ({regular with market := withRow market {localTest with kind := .changed .yes}}.findings scope),
  sample "RCR-558-PREISGEBUNDENE-VERGLEICHSMIETE" "Das als Vergleich benannte Entgelt steht aufgrund einer Förderzusage fest."
    ({regular with market := withRow market {localTest with fixedWithFundingCommitment := .yes}}.findings scope),
  sample "RCR-558-ENERGIEMERKMAL-OFFEN" "Die energetische Beschaffenheit der Vergleichswohnung konnte nicht eingeordnet werden."
    ({regular with market := withRow market {localTest with assessedFeatures := {localTest.assessedFeatures with energyCondition := .unknown}}}.findings scope),
  sample "RCR-558-FUENFZEHN-PROZENT" "Dieselben 18 Prozent passen bei gültiger örtlicher Verordnung nicht unter die abgesenkte Grenze. Die Verordnung ist fiktiv."
    ({regular with area := tightArea}.findings scope),
  sample "RCR-558-FREMDER-ORTSTEIL" "Die Wohnung liegt im Ortsteil Nord. Die geprüfte Verordnung benennt den Ortsteil Mitte."
    ({regular with area := anotherDistrict}.findings scope),
  sample "RCR-558-FUENFZEHN-EINSCHLIESSLICH" "Genau fünfzehn Prozent liegen im zulässigen Betragsbereich."
    ({requested regular 115000 with area := tightArea}.findings scope),
  sample "RCR-558-ZU-LANGE-VERORDNUNG" "Eine ausdrücklich fiktive Landesverordnung soll fünf Jahre und einen zusätzlichen Tag gelten."
    ({regular with area := {tightArea with designation := .identified {regulation with firstExcludedDay := .found (day 2030 1 2)} .yes .yes}}.findings scope),
  sample "RCR-558-VERORDNUNGSWIRKUNG-OFFEN" "Die Voraussetzungen der Gebietsausweisung sind geprüft. Ob die bezeichnete Verordnungsfassung in Kraft ist, bleibt offen."
    ({regular with area := unconfirmedArea}.findings scope),
  sample "RCR-558-GEBIETSBELEG-OFFEN" "Die gewöhnliche Grenze wäre eingehalten. Ob eine einschlägige Verordnung gilt, ist nicht geklärt."
    ({regular with area := {area with designation := .unknown}}.findings scope),
  sample "RCR-558-KAPPUNG-SONDERERHOEHUNG" "Die abgesenkte Grenze wird durch eine gewöhnliche Erhöhung von 14 Prozent und weitere 4 Prozent ausgenommene Erhöhung eingehalten."
    ({regular with area := tightArea, amounts := {account with exemptIncreaseCents := .found 4000}}.findings scope),
  sample "RCR-558-FEHLBELEGUNGSABGABE" "Mit Wegfall der öffentlichen Bindung erlischt die geprüfte Ausgleichspflicht. Die Erhöhung entspricht dem zuletzt geschuldeten Betrag."
    (bigIncrease.findings scope),
  sample "RCR-558-BINDUNGSWEGFALL-NACH-TAGESBEGINN" "Die öffentliche Bindung entfällt mittags am vorgesehenen Erhöhungstag. Bei dessen Beginn bestand sie noch."
    ({bigIncrease with relief := .release (endsAtStart 43200)}.findings scope),
  sample "RCR-558-WOFG-AUSGLEICH" "Derselbe Ausgleichsbetrag beruhte auf den Fachprämissen zu WoFG und Landesrecht."
    ({bigIncrease with relief := .release promotion}.findings scope),
  sample "RCR-558-WOFG-LANDESRECHT-OFFEN" "Die bundesrechtliche Grundlage ist festgestellt. Für die konkrete Ausgleichszahlung fehlt der Befund zur einschlägigen Landesvorschrift."
    ({bigIncrease with relief := .release missingStateLaw}.findings scope),
  sample "RCR-558-FALSCHER-GRUND-DER-BEFREIUNG" "Die Ausgleichspflicht endete aus einem anderen Grund."
    ({bigIncrease with relief := .release {legacy with ceasedBecauseOfEndOfBinding := .no}}.findings scope),
  sample "RCR-558-AUSGLEICH-ZU-NIEDRIG" "Auch unter Abzug des höchsten möglichen Ausgleichsbetrags wäre die Kappungsgrenze überschritten."
    ({bigIncrease with relief := .release {legacy with lastMonthlyCentsOwed := .found 1000}}.findings scope),
  sample "RCR-558-AUSGLEICH-TEIL-OFFEN" "Nur ein Teil der Erhöhung kann ausgenommen sein. Die rechtliche Zuordnung im gemischten Verlangen ist offen."
    ((requested bigIncrease 128001).findings scope),
  sample "RCR-558-AUSKUNFT-RECHTZEITIG" "Das Auskunftsverlangen ging genau vier Monate vor Ende der Bindung zu. Die Monatsfrist ist eingehalten."
    (info.findings scope (some response)),
  sample "RCR-558-AUSKUNFT-ZU-FRUEH" "Das Auskunftsverlangen ging einen Tag vor dem frühesten Zeitpunkt zu."
    ({info with received := .occurred (moment 2026 12 31)}.findings scope (some response)),
  sample "RCR-558-AUSKUNFT-ANTWORT-ZU-SPAET" "Die Antwort ging erst am Folgetag des Fristablaufs zu."
    (info.findings scope (some {response with received := .occurred (moment 2027 2 2)})),
  sample "RCR-558-DRITTMITTEL-GRENZE" "Ein Zuschuss und ein separat bezifferter jährlicher Zinsvorteil senken die Grenze auf 1.191 Euro monatlich."
    ({requested regular 119100 with funds := financed}.findings scope),
  sample "RCR-558-DRITTMITTEL-UEBERSCHRITTEN" "Der verlangte Cent über der angepassten Grenze ist nicht durch den geprüften Zustimmungsanspruch gedeckt."
    ({requested regular 119101 with funds := financed}.findings scope),
  sample "RCR-558-DRITTMITTEL-OFFEN" "Die Akte weist noch keine vollständige Prüfung der Drittmittel aus."
    ({regular with funds := {funds with completeReviewForThisDwelling := .unknown}}.findings scope),
  sample "RCR-558-NACHTEILIGE-KLAUSEL" "Eine Abrede lässt die Kappungsgrenze zum Nachteil des Mieters entfallen."
    [protectedFinding adverse scope],
  sample "RCR-558-KLAUSEL-OHNE-NACHTEIL" "Der konkrete Nachteil durch die Abrede ist ausdrücklich ausgeschlossen."
    [protectedFinding {adverse with harmsTenantByDepartingFromThisProvision := .no} scope]]

end Examples

def package : Package where
  id := "comparative-rent-increase"
  title := "Zustimmung zur Erhöhung auf die ortsübliche Vergleichsmiete (§ 558 BGB)"
  cases := Examples.cases

end GermanLegalLean.BGB.ComparativeRentIncrease
