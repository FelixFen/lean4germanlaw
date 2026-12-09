import GermanLegalLean.Statutes.BGB.MortgageEstablishmentAndScope
import GermanLegalLean.Statutes.BGB.LandRegisterPresumptions

namespace GermanLegalLean.BGB.MortgageOnMultipleParcels

open AvoidanceGrounds (Moment Observation)
open PerformanceBreach (Record Occurrence)
open MortgageEstablishmentAndScope (ActiveSecurity Money)

abbrev extensionSource := "bgb.1131.1.extends-to-added-parcel"
abbrev priorRightSource := "bgb.1131.2.prior-rights-on-added-parcel"
abbrev jointCollateralSource := "bgb.1132.1.1.whole-debt-on-each-parcel"
abbrev optionalPursuitSource := "bgb.1132.1.2.choose-parcel-whole-or-part"
abbrev allocationSource := "bgb.1132.2.1.distribute-liability"
abbrev allocationProcedureSource := "bgb.1132.2.2.release-procedural-analogy"

private def branch (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (atTime : Option Tick := none) : Branch String :=
  ⟨"mortgage-multiple-" ++ id, sources, subject, outcome, guard, if guard.established then atTime else none⟩

private def ordered (earlier later : Observation) (strict : Bool) (label source : String) : Guard :=
  match earlier, later with
  | .occurred a, .occurred b =>
    if strict && a.noLaterThan b && b.noLaterThan a then .fact label .unknown [source]
    else .check label (a.noLaterThan b)
  | .disputed, _ | _, .disputed => .fact label .disputed [source]
  | .absent, _ | _, .absent => .fact label .no [source]
  | _, _ => .fact label .unknown [source]

private def tickMatches (t : Moment) (k : Tick) (source : String) : Guard :=
  match t.tick? with
  | some value => .check "Kalenderzeit und Grundbuchakte bezeichnen dieselbe Ereignismarke" (value == k)
  | none => .fact "Vereinbarte Kalender-Zeitmarke für dieselbe Ereigniszeit in der Grundbuchakte" .unknown [source]

private def amount (m : Money) : String := s!"{m.units} {m.currencyUnit}"

structure Attribution where
  security : ActiveSecurity
  register : LandRegisterPresumptions.ReorganizationFacts
  entered : Observation
  mortgageExistedOnMainWhenAdded : Evidence := .unknown
  deriving Repr

def Attribution.added (f : Attribution) : Option String :=
  match f.register.operation with
  | .attribution part _ => some part
  | _ => none

def Attribution.scope (f : Attribution) : Guard :=
  let source := extensionSource
  let m := f.security.mortgage
  .all [f.security.guard, (LandRegisterPresumptions.attributionRule f.register).guard,
    .check "Hypothek betrifft gerade das Hauptgrundstück der gerichteten Zuschreibung"
      (match f.register.operation with | .attribution _ main => main == m.land.id | _ => false),
    tickMatches m.asOf f.register.asOf source,
    f.entered.seen m.asOf "Rechtswirksame Zuschreibung des konkret bezeichneten Grundstücks" [source],
    f.register.entry.guard "Eintragungsereignis gehört derselben Zeitmarke an" [source] (fun e =>
      match f.entered.when? with
      | some atTime => tickMatches atTime e.observation.atTime source
      | none => .fact "Kalenderzeit des konkreten Grundbucheintrags" .unknown [source]),
    ordered f.security.began f.entered true "Hypothek an dem Hauptgrundstück bestand bereits vor der Zuschreibung" source,
    .fact "Die bezeichnete Hypothek bestand im Zeitpunkt der Zuschreibung noch an genau diesem Hauptgrundstück"
      f.mortgageExistedOnMainWhenAdded [source]]

def mortgageExtendsAfterAttributionRule (f : Attribution) : Branch String :=
  let source := extensionSource
  branch "extends-to-parcel-added-to-main-land" [source] f.security.mortgage.id
    s!"Die auf dem Hauptgrundstück bestehende Hypothek erstreckt sich mit Zuschreibung auf {f.added.getD "das bezeichnete Grundstück"}."
    f.scope (f.entered.when?.bind Moment.tick?)

structure RightOnAddedParcel where
  id : String
  parcel : String
  holder : String
  began : Observation
  existingRemBurdenAtAttribution : Evidence := .unknown
  deriving Repr

def existingRightKeepsRankRule (f : Attribution) (r : RightOnAddedParcel) : Branch String :=
  let source := priorRightSource
  branch "existing-right-on-added-parcel-prior" [source] r.id
    s!"Das bereits auf dem zugeschriebenen Grundstück bestehende Recht von {r.holder} hat Vorrang vor der darauf erstreckten Hypothek."
    (.all [f.scope,
      .check "Rangfrage betrifft ein konkretes anderes Recht auf genau dem zugeschriebenen Grundstück"
        (!r.id.isEmpty && !r.holder.isEmpty && r.id != f.security.mortgage.id && some r.parcel == f.added),
      ordered r.began f.entered true "Drittrecht ist rechtlich bereits vor Zuschreibung entstanden" source,
      .fact "Grundstück war bei Zuschreibung im geprüften Umfang mit diesem dinglichen Recht belastet"
        r.existingRemBurdenAtAttribution [source]]) (f.entered.when?.bind Moment.tick?)

structure ParcelSecurity where
  security : ActiveSecurity
  group : String
  partOfThisWholeMortgage : Evidence := .unknown
  deriving Repr

structure WholeMortgage where
  id : String
  creditor : String
  singleClaim : String
  asOf : Moment
  outstanding : Money
  debtAmountLegallyDetermined : Evidence := .unknown
  parcels : List ParcelSecurity
  parcelsComplete : Evidence := .unknown
  deriving Repr

def WholeMortgage.parcelIds (f : WholeMortgage) : List String :=
  f.parcels.map (·.security.mortgage.land.id)

def ParcelSecurity.scope (p : ParcelSecurity) (f : WholeMortgage) : Guard :=
  let m := p.security.mortgage
  .all [p.security.guard,
    .check "Grundpfandrecht ist derselben Gesamthypothek, Forderung, Partei und Bewertung zugeordnet"
      (p.group == f.id && m.creditor == f.creditor && m.securedClaim == f.singleClaim &&
        m.asOf.noLaterThan f.asOf && f.asOf.noLaterThan m.asOf),
    .fact "Die bezeichnete Belastung dieses Grundstücks ist rechtlich Bestandteil genau derselben Gesamthypothek"
      p.partOfThisWholeMortgage [jointCollateralSource]]

def WholeMortgage.scope (f : WholeMortgage) : Guard := .all [
  .check "Gesamthypothek, genau eine gesicherte Forderung und Hypothekengläubiger sind bestimmt"
    (!f.id.isEmpty && !f.singleClaim.isEmpty && !f.creditor.isEmpty),
  .check "Haftungsbetrag ist positiv und in einer konkret angegebenen Einheit bestimmt" f.outstanding.positive,
  .fact "Der offene Betrag dieser einen Forderung im geprüften Umfang ist rechtlich bestimmt"
    f.debtAmountLegallyDetermined [jointCollateralSource],
  .check "Grundstücke sind unterscheidbar und nicht mehrfach erfasst" (f.parcelIds.eraseDups.length == f.parcelIds.length),
  .any [.check "Mindestens zwei bezeichnete Grundstücke sind mit dieser Gesamthypothek belastet" (f.parcels.length ≥ 2),
    .fact "Mindestens ein weiteres zugeordnetes Grundstück könnte in Betracht kommen"
      (absentEvidence f.parcelsComplete) [jointCollateralSource]],
  .all (f.parcels.map (·.scope f))]

def WholeMortgage.parcel (f : WholeMortgage) (id : String) : Option ParcelSecurity :=
  f.parcels.find? (fun p => p.security.mortgage.land.id == id)

def WholeMortgage.containsParcel (f : WholeMortgage) (parcel : String) (source : String) : Guard :=
  match f.parcel parcel with
  | some entry => entry.scope f
  | none => .fact "Zu dieser Gesamthypothek gehört das konkret bezeichnete Grundstück"
      (absentEvidence f.parcelsComplete) [source]

structure ParcelAllocation where
  parcel : String
  mortgageOnParcel : String
  retain : Money
  instrument : LandRegisterTransactions.ReleaseFacts
  legallyRightExtent : Evidence := .unknown
  burdens : LandRegisterTransactions.BurdensAssessment := {}
  application : Record LandRegisterTransactions.RegisterApplication := {}
  restriction : Record LandRegisterTransactions.RestrictionEvent := {}
  declarationCancelledBeforeRestriction : Evidence := .unknown
  deriving Repr

structure AllocationCase where
  portfolio : WholeMortgage
  plan : String
  creditor : String
  sameAllocationAcrossParcels : Evidence := .unknown
  allocations : List ParcelAllocation
  deriving Repr

def ParcelAllocation.identified (p : ParcelAllocation) (f : AllocationCase) : Guard :=
  let source := allocationSource
  .all [f.portfolio.containsParcel p.parcel source,
    .check "Der zugeteilte Betrag hat dieselbe konkrete Währung und übersteigt den Gesamtausstand nicht"
      (p.retain.currencyUnit == f.portfolio.outstanding.currencyUnit && p.retain.units ≤ f.portfolio.outstanding.units),
    match f.portfolio.parcel p.parcel with
    | some row => .all [
        .check "Grundstück und Hypothekenposition betreffen genau denselben Aufteilungsplan"
          (!p.mortgageOnParcel.isEmpty && p.mortgageOnParcel == row.security.mortgage.id),
        if p.retain.units < f.portfolio.outstanding.units then
          .check "Minderungsakte bezeichnet den richtigen Gegenstand, Hypothekengläubiger und Eigentümer"
            (p.instrument.matter.parcel == p.parcel && p.instrument.matter.holder == f.creditor &&
              p.instrument.matter.other == row.security.mortgage.owner)
        else .top]
    | none => .fact "Passende Hypothekenposition für das bezeichnete Grundstück" .unknown [source]]

def AllocationCase.planGuard (f : AllocationCase) : Guard :=
  let source := allocationSource
  let keys := f.allocations.map (·.parcel)
  .all [f.portfolio.scope, .check "Verteilungsplan und handelnder Hypothekengläubiger sind bezeichnet"
      (!f.plan.isEmpty && f.creditor == f.portfolio.creditor),
    .fact "Zuordnungen der Beträge gehören zu demselben rechtlich geprüften Verteilungsplan"
      f.sameAllocationAcrossParcels [source],
    .fact "Gesamtbestand der betroffenen Grundstücke ist festgestellt"
      (if f.portfolio.parcelsComplete == .no then .unknown else f.portfolio.parcelsComplete) [source],
    .check "Für jedes einzelne Grundstück des Plans ist genau ein Betrag zugeteilt"
      (keys.eraseDups.length == keys.length && keys.all f.portfolio.parcelIds.contains &&
        f.portfolio.parcelIds.all keys.contains),
    .check "Verteilt wird genau die Höhe der einen gesicherten Forderung"
      (f.allocations.foldl (fun sum allocation => sum + allocation.retain.units) 0 == f.portfolio.outstanding.units),
    .all (f.allocations.map (·.identified f))]

def allocationPowerRule (f : AllocationCase) : Branch String :=
  branch "creditor-may-allocate-outstanding-amount" [allocationSource] f.portfolio.id
    "Der Hypothekengläubiger darf die eine gesicherte Forderung in der konkret bezeichneten Weise auf die einzelnen Grundstücke verteilen."
    f.planGuard

def ParcelAllocation.protectionFacts (f : ParcelAllocation) : LandRegisterTransactions.ProtectionFacts :=
  ⟨.relinquishment f.instrument, f.application, f.restriction, f.declarationCancelledBeforeRestriction⟩

def ParcelAllocation.restrictionsClearedAt (f : ParcelAllocation) (time : Tick) : Guard :=
  let source := allocationProcedureSource
  let needed := f.restriction.guard "Einschlägige Verfügungsbeschränkung vor oder bei der Eintragung" [source] (fun r => .all [
    r.observation.observed time "Konkrete Verfügungsbeschränkung" [source],
    .check "Beschränkung betrifft denselben Berechtigten und die bezeichnete Grundstückszuordnung"
      (r.matter == f.instrument.matter.id && r.restrictedPerson == f.instrument.matter.holder),
    if r.observation.atTime == time then
      .fact "Eigenständige Beschränkung war bei gleich datierter Registerwirkung rechtlich bereits wirksam"
        .unknown [source]
    else .top,
    .fact "Beschränkung betrifft die konkret geprüfte Verfügung" r.affectsThisDisposition [source]])
  .any [.deny needed, LandRegisterTransactions.dispositionProtectionGuard f.protectionFacts]

def ParcelAllocation.effectiveGuard (p : ParcelAllocation) (f : AllocationCase) : Guard :=
  let source := allocationProcedureSource
  let reducer := LandRegisterTransactions.releaseWithThirdRightsRule p.instrument p.burdens
  .all [p.identified f,
    if p.retain.units == f.portfolio.outstanding.units then .top
    else .all [tickMatches f.portfolio.asOf p.instrument.matter.asOf source,
      .fact "Aufgabeerklärung und Registervollzug betreffen genau den ausscheidenden Teil der Grundstückshaftung und lassen den zugeteilten Betrag bestehen"
        p.legallyRightExtent [source],
      reducer.guard,
      match p.instrument.completion with
      | some time => p.restrictionsClearedAt time
      | none => .fact "Zeitlich zugeordneter Vollzug der Rechtsänderung im Grundbuch" .unknown [source]]]

def AllocationCase.appliedAt (f : AllocationCase) : Option Tick :=
  let reduced := f.allocations.filter (fun p => p.retain.units < f.portfolio.outstanding.units)
  (reduced.map (·.instrument.completion)).foldl
    (fun accumulated next => do
      let past ← accumulated
      let time ← next
      pure (max past time)) (some 0)

def AllocationCase.effective (f : AllocationCase) : Guard :=
  .all [f.planGuard, .all (f.allocations.map (·.effectiveGuard f))]

def allocationProtectionRule (f : AllocationCase) (p : ParcelAllocation) : Branch String :=
  let source := allocationProcedureSource
  let matchesPlan := f.allocations.any fun planned =>
    planned.parcel == p.parcel && planned.mortgageOnParcel == p.mortgageOnParcel &&
      planned.retain.units == p.retain.units && planned.retain.currencyUnit == p.retain.currencyUnit &&
      planned.instrument.matter.id == p.instrument.matter.id && planned.instrument.right == p.instrument.right
  branch "partial-release-protected-against-later-restriction" [source] p.parcel
    "Die spätere Beschränkung lässt die vor ihr bindende und beantragte Erklärung im konkret bezeichneten Haftungsumfang entsprechend § 878 wirksam."
    (.all [f.planGuard, p.identified f,
      .check "Schutzfrage betrifft tatsächlich die zugeordnete Einzelgrundbuchakte dieses Verteilungsplans" matchesPlan,
      .fact "Schutzfrage betrifft den konkret aufgegebenen Ausschnitt der vorgesehenen Haftungsverteilung"
        p.legallyRightExtent [source],
      LandRegisterTransactions.dispositionProtectionGuard p.protectionFacts])
    (p.restriction.selected.map (·.observation.atTime))

def allocationLimitRule (f : AllocationCase) (parcel : String) : Branch String :=
  let source := allocationSource
  let assigned := f.allocations.find? (fun p => p.parcel == parcel)
  branch "liability-limited-to-allocated-amount" [source, allocationProcedureSource] parcel
    s!"Das bezeichnete Grundstück haftet nach wirksamer Verteilung nur für {assigned.map (fun p => amount p.retain) |>.getD "den zugeteilten Betrag"}."
    (.all [f.effective, .check "Dieses Grundstück gehört zum wirksam ausgeführten Verteilungsplan" assigned.isSome])
    f.appliedAt

structure PortfolioReview where
  portfolio : WholeMortgage
  allocation : Record AllocationCase := {}
  deriving Repr

def PortfolioReview.matchesAllocation (f : PortfolioReview) (a : AllocationCase) : Guard :=
  let source := allocationSource
  let past := a.portfolio.parcelIds
  let actual := f.portfolio.parcelIds
  let sameRight (p : ParcelSecurity) (q : ParcelSecurity) :=
    p.security.mortgage.id == q.security.mortgage.id && p.security.mortgage.land.id == q.security.mortgage.land.id
  .all [.check "Verteilungsplan betrifft genau diese Gesamthypothek, denselben Gläubiger, dieselbe Forderung und Bewertung"
    (a.portfolio.id == f.portfolio.id && a.portfolio.creditor == f.portfolio.creditor &&
      a.portfolio.singleClaim == f.portfolio.singleClaim && past.all actual.contains && actual.all past.contains &&
      f.portfolio.parcels.all (fun property => a.portfolio.parcels.any (sameRight property)) &&
      a.portfolio.outstanding.units == f.portfolio.outstanding.units &&
      a.portfolio.outstanding.currencyUnit == f.portfolio.outstanding.currencyUnit &&
      a.portfolio.asOf.noLaterThan f.portfolio.asOf && f.portfolio.asOf.noLaterThan a.portfolio.asOf),
    f.portfolio.scope,
    .fact "Verteilungsplan ist der rechtlich geprüften einzelnen Hypothekenlage zugeordnet"
      a.sameAllocationAcrossParcels [source]]

def PortfolioReview.hasEffectiveAllocation (f : PortfolioReview) : Guard :=
  f.allocation.guard "Wirksame Verteilung in derselben Hypothekenakte" [allocationSource] (fun a =>
    .all [f.matchesAllocation a, a.effective])

def PortfolioReview.hasEffectiveReduction (f : PortfolioReview) (parcel : String) : Guard :=
  f.allocation.guard "In diesem Plan bereits eingetretene wirksame Haftungsreduzierung für das bestimmte Grundstück"
    [allocationProcedureSource] fun a => .all [
    f.matchesAllocation a, a.planGuard,
    match a.allocations.find? (fun p => p.parcel == parcel) with
    | none => .check "Grundstück gehört zum konkret bezeichneten Verteilungsplan" false
    | some row => .all [
        .check "Der Plan setzt die Haftung des konkret bezeichneten Grundstücks herab"
          (row.retain.units < f.portfolio.outstanding.units),
        row.effectiveGuard a]]

def reducedLiabilityRule (f : PortfolioReview) (parcel : String) : Branch String :=
  let source := allocationProcedureSource
  let row := f.allocation.selected.bind (fun a => a.allocations.find? (fun p => p.parcel == parcel))
  branch "effective-partial-release-on-particular-parcel" [source] parcel
    s!"Die dingliche Haftung des bezeichneten Grundstücks ist im vollzogenen Ausschnitt wirksam auf {row.map (fun p => amount p.retain) |>.getD "den zugeteilten Betrag"} reduziert."
    (f.hasEffectiveReduction parcel) (row.bind (·.instrument.completion))

def wholeLiabilityRule (f : PortfolioReview) (parcel : String) : Branch String :=
  let source := jointCollateralSource
  branch "parcel-liable-for-the-one-whole-debt" [source] parcel
    s!"Im Fall der geprüften Gesamthypothek haftet das bezeichnete Grundstück vor Aufteilung oder eigener wirksamer Haftungsreduzierung für die eine offene Forderung von {amount f.portfolio.outstanding}."
    (.all [f.portfolio.scope, f.portfolio.containsParcel parcel source,
      .deny (.any [f.hasEffectiveAllocation, f.hasEffectiveReduction parcel])])

structure RealizationRequest where
  portfolio : PortfolioReview
  targetParcel : String
  creditor : String
  desiredRecovery : Money
  claimOutstandingInRequestedExtent : Evidence := .unknown
  deriving Repr

def choiceOfParcelRule (f : RealizationRequest) : Branch String :=
  let source := optionalPursuitSource
  let m := f.portfolio.portfolio
  branch "creditor-may-choose-source-parcel" [source] f.targetParcel
    s!"Der Hypothekengläubiger darf für insgesamt höchstens {amount m.outstanding} aus der einen Forderung im konkret geprüften Umfang von {amount f.desiredRecovery} Befriedigung aus diesem Grundstück suchen."
    (.all [(wholeLiabilityRule f.portfolio f.targetParcel).guard,
      .check "Antrag betrifft die richtige Hypothekengläubigerin oder den richtigen Hypothekengläubiger und bleibt im Betrag dieser einzigen Forderung"
        (f.creditor == m.creditor && f.desiredRecovery.positive &&
          f.desiredRecovery.currencyUnit == m.outstanding.currencyUnit && f.desiredRecovery.units ≤ m.outstanding.units),
      .fact "Die eine Forderung ist in diesem Umfang noch offen und durch diese Hypothek gesichert"
        f.claimOutstandingInRequestedExtent [source]])

def pursuitWithinAllocatedLimitRule (f : RealizationRequest) : Branch String :=
  let source := allocationSource
  let m := f.portfolio.portfolio
  let cap := match f.portfolio.allocation.selected with
    | none => .fact "Bezeichneter Haftungsanteil des ausgewählten Grundstücks" .unknown [source]
    | some allocation =>
      match allocation.allocations.find? (fun row => row.parcel == f.targetParcel) with
      | none => .check "Ein Haftungsanteil des ausgewählten Grundstücks ist im Plan zugeordnet" false
      | some chosen =>
        .check "Begehrter Betrag bleibt innerhalb des zugeteilten Haftungsanteils"
          (chosen.retain.currencyUnit == f.desiredRecovery.currencyUnit && f.desiredRecovery.units ≤ chosen.retain.units)
  branch "creditor-may-pursue-within-allocated-amount" [source, optionalPursuitSource] f.targetParcel
    s!"Aus diesem Grundstück darf im Umfang von {amount f.desiredRecovery} Befriedigung innerhalb der wirksam zugeteilten Haftungsgrenze gesucht werden."
    (.all [m.scope, .any [f.portfolio.hasEffectiveAllocation, f.portfolio.hasEffectiveReduction f.targetParcel], cap,
      .check "Begehrter Betrag ist positiv und betrifft den bezeichneten Hypothekengläubiger"
        (f.creditor == m.creditor && f.desiredRecovery.positive),
      .fact "Die eine Forderung ist in diesem Umfang noch offen und durch diese Hypothek gesichert"
        f.claimOutstandingInRequestedExtent [source]])

private def instant (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Moment :=
  ⟨Std.Time.PlainDate.ofYearMonthDayClip y m d, 0⟩
private def day (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Observation :=
  .occurred (instant y m d)
private def marker (y : Std.Time.Year.Offset) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick :=
  (instant y m d).tick?.getD 0
private def recorded (label : String) (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Occurrence :=
  ⟨label, marker 2028 m d, .yes⟩
private def closed (item : α) : Record α := ⟨some item, .yes⟩
private def absent : Record α := { closed := .yes }
private def openResult (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

private def plot (id : String) : Possession.Thing := ⟨id, .land⟩
private def a := plot "Grundstück A"
private def b := plot "Grundstück B"
private def c := plot "Grundstück C"
private def review := instant 2028 12 31
private def reviewTick := marker 2028 12 31
private def principal : Money := ⟨1000, "Cent"⟩
private def atA : ActiveSecurity := ⟨⟨"Hypothek H-A", a, "O", "H", "Darlehensforderung F", .yes, review⟩,
  day 2027 1 4, .yes, .yes⟩
private def atC : ActiveSecurity := { atA with mortgage := {
  atA.mortgage with id := "Hypothek H-C", land := c, owner := "P" } }
private def attributionEntry : LandRegisterPresumptions.ReorganizationEntry := ⟨recorded "B zu A zugeschrieben" 2 10,
  "Zuschreibung BA", "Amt G", .attribution b.id a.id, .yes⟩
private def register : LandRegisterPresumptions.ReorganizationFacts := {
  id := attributionEntry.matter
  owner := "O"
  registry := attributionEntry.registry
  operation := .attribution b.id a.id
  ownersAtEntry := [⟨a.id, "O", .yes⟩, ⟨b.id, "O", .yes⟩]
  entry := closed attributionEntry
  arrangedByOwner := .yes
  compliesWithGBO := .yes
  asOf := reviewTick
}
private def attributed : Attribution := ⟨atA, register, day 2028 2 10, .yes⟩
private def prior : RightOnAddedParcel := ⟨"Dienstbarkeit B", b.id, "Q", day 2027 1 10, .yes⟩

private def group : WholeMortgage := ⟨"Gesamthypothek GH", "H", "Darlehensforderung F", review, principal, .yes,
  [⟨atA, "Gesamthypothek GH", .yes⟩, ⟨atC, "Gesamthypothek GH", .yes⟩], .yes⟩
private def beforeAllocation : PortfolioReview := ⟨group, absent⟩
private def demandOnC : RealizationRequest := ⟨beforeAllocation, c.id, "H", ⟨400, "Cent"⟩, .yes⟩

private def releaseFor (s : ActiveSecurity) (label : String)
    (divested entry : Occurrence) : LandRegisterTransactions.ReleaseFacts :=
  let parcel := s.mortgage.land.id
  let matter : LandRegisterTransactions.Matter :=
    ⟨"Verteilung für " ++ parcel, parcel, s.mortgage.creditor, s.mortgage.owner, "Amt G", .yes, reviewTick⟩
  let declaration : LandRegisterTransactions.ReleaseDeclaration :=
    ⟨divested, matter.id, label, matter.holder, .registry matter.registry, .yes, .yes⟩
  let deletion : LandRegisterTransactions.RegisterRecord :=
    ⟨entry, matter.id, matter.registry, .deletion, .yes⟩
  ⟨matter, label, closed declaration, closed deletion, absent, .no, .yes⟩

private def releaseAtA := releaseFor atA "Aufgegebener Haftungsausschnitt von H-A" (recorded "Erklärung zum Amt A" 3 5)
  (recorded "Teilweise Löschung am Grundstück A" 3 12)
private def releaseAtC := releaseFor atC "Aufgegebener Haftungsausschnitt von H-C" (recorded "Erklärung zum Amt C" 3 6)
  (recorded "Teilweise Löschung am Grundstück C" 3 20)
private def allocA : ParcelAllocation := ⟨a.id, atA.mortgage.id, ⟨600, "Cent"⟩, releaseAtA, .yes, ⟨[], .yes⟩, absent, absent, .no⟩
private def allocC : ParcelAllocation := ⟨c.id, atC.mortgage.id, ⟨400, "Cent"⟩, releaseAtC, .yes, ⟨[], .yes⟩, absent, absent, .no⟩
private def plan : AllocationCase := ⟨group, "Verteilungsplan V", "H", .yes, [allocA, allocC]⟩
private def partlyApplied : AllocationCase := { plan with allocations := [allocA, { allocC with
  instrument := { releaseAtC with deletion := absent } }] }
private def afterAllocation : PortfolioReview := ⟨group, closed plan⟩
private def afterPartial : PortfolioReview := ⟨group, closed partlyApplied⟩
private def releaseAllAtC := releaseFor atC "Gesamter Haftungsumfang von H-C" (recorded "Gesamte Freigabe auf C erklärt" 3 6)
  (recorded "Gesamte Haftung auf C gelöscht" 3 20)
private def wholeOnA : AllocationCase := { plan with allocations := [
  { allocA with retain := principal, instrument := { releaseAtA with deletion := absent, declaration := absent } },
  { allocC with retain := ⟨0, "Cent"⟩, instrument := releaseAllAtC }] }

private def thirdConsent : LandRegisterTransactions.ThirdPartyDeclaration :=
  ⟨recorded "Q stimmt der Teilfreigabe zu" 3 15, releaseAtC.matter.id, "Drittrecht Q an H-C", "Q",
    .registry releaseAtC.matter.registry, .yes⟩
private def directThird : LandRegisterTransactions.ThirdBurden :=
  ⟨thirdConsent.thirdRight, "Q", .directlyOnRight, .yes, .yes, .yes,
    some releaseAtC.matter.other, closed thirdConsent⟩
private def cThird : ParcelAllocation := { allocC with burdens := ⟨[directThird], .yes⟩ }
private def planThird : AllocationCase := { plan with allocations := [allocA, cThird] }

private def lateRestriction : LandRegisterTransactions.RestrictionEvent :=
  ⟨recorded "Verfügungsbeschränkung bei H" 3 10, releaseAtC.matter.id, "H", .yes⟩
private def application : LandRegisterTransactions.RegisterApplication :=
  ⟨recorded "Passender Löschungsantrag für C" 3 8, releaseAtC.matter.id, releaseAtC.matter.registry,
    .deletion, .yes⟩
private def cProtected : ParcelAllocation := {
  allocC with
  application := closed application
  restriction := closed lateRestriction
}
private def planProtected : AllocationCase := { plan with allocations := [allocA, cProtected] }
private def wrongMortgageInPlan : AllocationCase := { plan with portfolio := { group with parcels := [
  ⟨atA, group.id, .yes⟩,
  ⟨{ atC with mortgage := { atC.mortgage with id := "Sachlich andere Hypothek" } }, group.id, .yes⟩] } }

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem attributionAndPriorityCases :
    (mortgageExtendsAfterAttributionRule attributed).eventAt = some (marker 2028 2 10) ∧
    (mortgageExtendsAfterAttributionRule { attributed with security := atC }).guard.established false = true ∧
    (mortgageExtendsAfterAttributionRule { attributed with entered := day 2028 2 11 }).guard.established false = true ∧
    (existingRightKeepsRankRule attributed prior).eventAt = some (marker 2028 2 10) ∧
    (existingRightKeepsRankRule attributed { prior with parcel := a.id }).guard.established false = true ∧
    (existingRightKeepsRankRule attributed { prior with began := day 2028 2 11 }).guard.established false = true ∧
    openResult (existingRightKeepsRankRule attributed { prior with began := day 2028 2 10 }) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem oneDebtMultipleParcelsCases :
    (wholeLiabilityRule beforeAllocation a.id).supported = true ∧
    (wholeLiabilityRule beforeAllocation c.id).supported = true ∧
    (wholeLiabilityRule beforeAllocation b.id).guard.established false = true ∧
    (choiceOfParcelRule demandOnC).supported = true ∧
    (choiceOfParcelRule { demandOnC with targetParcel := a.id, desiredRecovery := principal }).supported = true ∧
    (choiceOfParcelRule { demandOnC with desiredRecovery := ⟨1001, "Cent"⟩ }).guard.established false = true ∧
    openResult (wholeLiabilityRule { beforeAllocation with allocation := {} } a.id) = true ∧
    (wholeLiabilityRule { beforeAllocation with allocation := closed wrongMortgageInPlan } a.id).supported = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem allocationAndParticularReductionCases :
    (allocationPowerRule plan).supported = true ∧
    (allocationPowerRule { plan with allocations := [allocA, { allocC with retain := ⟨500, "Cent"⟩ }] }).guard.established false = true ∧
    (allocationLimitRule plan c.id).eventAt = some (marker 2028 3 20) ∧
    (allocationLimitRule wholeOnA a.id).eventAt = some (marker 2028 3 20) ∧
    (allocationLimitRule partlyApplied c.id).guard.established false = true ∧
    (reducedLiabilityRule afterPartial a.id).eventAt = some (marker 2028 3 12) ∧
    (wholeLiabilityRule afterPartial a.id).guard.established false = true ∧
    (wholeLiabilityRule afterPartial c.id).supported = true ∧
    (wholeLiabilityRule afterAllocation c.id).guard.established false = true ∧
    (pursuitWithinAllocatedLimitRule { demandOnC with portfolio := afterAllocation }).supported = true ∧
    (pursuitWithinAllocatedLimitRule { demandOnC with portfolio := afterAllocation, desiredRecovery := ⟨401, "Cent"⟩ }).guard.established false = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem thirdConsentAndProtectionCases :
    (allocationLimitRule planThird c.id).supported = true ∧
    (allocationLimitRule { planThird with allocations := [allocA, { cThird with burdens :=
      ⟨[{ directThird with consent := absent }], .yes⟩ }] } c.id).guard.established false = true ∧
    (allocationProtectionRule planProtected cProtected).eventAt = some (marker 2028 3 10) ∧
    (allocationProtectionRule planProtected { cProtected with retain := ⟨390, "Cent"⟩ }).guard.established false = true ∧
    (allocationLimitRule planProtected c.id).eventAt = some (marker 2028 3 20) ∧
    (allocationLimitRule { planProtected with allocations := [allocA, { cProtected with application := closed {
      application with observation := recorded "Antrag erstmals nach Beschränkung" 3 11 } }] } c.id).guard.established false = true ∧
    (allocationProtectionRule planProtected { cProtected with instrument := { releaseAtC with deletion := absent } }).supported = true ∧
    (allocationLimitRule { planProtected with allocations := [allocA, { cProtected with instrument := {
      releaseAtC with deletion := absent } }] } c.id).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (issues : List String := []) : PackageCase :=
  ⟨"GM-" ++ id, description, findings, some reviewTick, [], issues⟩

private def examples : List PackageCase := [
  demo "BESTEHENDE-HYPOTHEK-ERSTRECKT" "B wird A am 10. Februar wirksam zugeschrieben. Das Hauptgrundstück A ist in diesem Zeitpunkt bereits mit H-A belastet."
    [mortgageExtendsAfterAttributionRule attributed],
  demo "FALSCHE-HAUPTPARZELLE" "B wird allein A zugeschrieben. Die geprüfte Hypothek betrifft dagegen Grundstück C."
    [mortgageExtendsAfterAttributionRule { attributed with security := atC }],
  demo "FALSCHE-ZEITMARKE" "Der angegebene Kalenderzeitpunkt der Zuschreibung passt nicht zu der konkreten Eintragung im Grundbuch."
    [mortgageExtendsAfterAttributionRule { attributed with entered := day 2028 2 11 }],
  demo "DRITTRECHT-AUF-B-HAT-VORRANG" "Eine genau bezeichnete Dienstbarkeit belastet B schon vor der Zuschreibung zu A."
    [existingRightKeepsRankRule attributed prior],
  demo "DRITTRECHT-AUF-A" "Die geprüfte Dienstbarkeit belastet nur A und nicht das zugeschriebene Grundstück B."
    [existingRightKeepsRankRule attributed { prior with parcel := a.id }],
  demo "DRITTRECHT-SPAETER" "Die geprüfte Dienstbarkeit entsteht erst nach der Zuschreibung des Grundstücks B."
    [existingRightKeepsRankRule attributed { prior with began := day 2028 2 11 }],
  demo "DRITTRECHT-GLEICHE-ZEITMARKE" "Die Grundbuchakte ordnet die Zuschreibung und das andere Recht derselben Zeitmarke zu. Die rechtliche Reihenfolge bleibt ungeklärt."
    [existingRightKeepsRankRule attributed { prior with began := day 2028 2 10 }],
  demo "EINE-FORDERUNG-ZWEI-GRUNDSTUECKE" "Darlehensforderung F ist mit 1000 Cent offen. A und C gehören zur selben Gesamthypothek und haften ohne Aufteilung."
    [wholeLiabilityRule beforeAllocation a.id, wholeLiabilityRule beforeAllocation c.id],
  demo "GANZES-ODER-TEIL" "H will die einmal bestehende offene Forderung vollständig aus A oder zu 400 Cent aus C befriedigen."
    [choiceOfParcelRule { demandOnC with targetParcel := a.id, desiredRecovery := principal }, choiceOfParcelRule demandOnC],
  demo "MEHR-ALS-DIE-EINE-FORDERUNG" "Die Vollstreckung soll einen Betrag von 1001 Cent aus der nur zu 1000 Cent offenen Forderung erfassen."
    [choiceOfParcelRule { demandOnC with desiredRecovery := ⟨1001, "Cent"⟩ }],
  demo "VERTEILUNG-UNGEKLAERT" "A und C sind richtig zugeordnet, aber ob es bereits eine wirksame Verteilung gab, bleibt offen."
    [wholeLiabilityRule { beforeAllocation with allocation := {} } a.id],
  demo "VERTEILUNG-600-400" "H verteilt die offene Forderung zu 600 Cent auf A und zu 400 Cent auf C. Beide Rechtsänderungen sind nachweislich in genau diesem Umfang vollzogen, zuletzt am 20. März."
    [allocationPowerRule plan, allocationLimitRule plan a.id, allocationLimitRule plan c.id, wholeLiabilityRule afterAllocation c.id],
  demo "VERTEILUNG-FALSCHE-SUMME" "Beim angegebenen Bestand von 1000 Cent weist der Plan den Grundstücken zusammen 1100 Cent zu."
    [allocationPowerRule { plan with allocations := [allocA, { allocC with retain := ⟨500, "Cent"⟩ }] }],
  demo "VERTEILUNG-1000-0" "Die Haftung von A soll unverändert 1000 Cent betragen. Der entsprechende Ausschnitt auf C wird in der zugeordneten Akte vollständig gelöscht."
    [allocationLimitRule wholeOnA a.id, allocationLimitRule wholeOnA c.id],
  demo "VERTEILUNG-TEILVOLLZUG" "Nur die Haftungsreduzierung für A ist bereits wirksam im Register vollzogen. Die entsprechende Löschung auf C steht ausdrücklich aus."
    [reducedLiabilityRule afterPartial a.id, allocationLimitRule partlyApplied c.id,
      wholeLiabilityRule afterPartial a.id, wholeLiabilityRule afterPartial c.id],
  demo "VERTEILUNG-HAFTUNGSGRENZE" "Nach wirksamem Gesamtvollzug haftet C für 400 Cent. Geprüft werden getrennte Befriedigungsbegehren über 400 und über 401 Cent."
    [pursuitWithinAllocatedLimitRule { demandOnC with portfolio := afterAllocation },
      pursuitWithinAllocatedLimitRule { demandOnC with portfolio := afterAllocation, desiredRecovery := ⟨401, "Cent"⟩ }],
  demo "VERTEILUNG-DRITTES-RECHT-ZUSTIMMUNG" "Der von der Teilfreigabe betroffene Q hat das konkret bezeichnete Recht an H-C. Seine wirksame Zustimmung geht vor der Löschung beim Amt ein."
    [allocationLimitRule planThird c.id],
  demo "VERTEILUNG-DRITTES-RECHT-FEHLENDE-ZUSTIMMUNG" "Die erforderliche Zustimmung des Q zur Teilfreigabe auf C fehlt ausdrücklich."
    [allocationLimitRule { planThird with allocations := [allocA, { cThird with burdens :=
      ⟨[{ directThird with consent := absent }], .yes⟩ }] } c.id],
  demo "VERTEILUNG-BESCHRAENKUNG-NACH-BINDUNG-UND-ANTRAG" "Die an das Amt gerichtete bindende Erklärung und der richtige Löschungsantrag gehen der Verfügungsbeschränkung vom 10. März voraus. Die passende Eintragung wird am 20. März vollzogen."
    [allocationProtectionRule planProtected cProtected, allocationLimitRule planProtected c.id],
  demo "VERTEILUNG-ANTRAG-NACH-BESCHRAENKUNG" "Der Löschungsantrag geht erst nach der für genau diesen Vorgang einschlägigen Beschränkung ein."
    [allocationLimitRule { planProtected with allocations := [allocA, { cProtected with application := closed {
      application with observation := recorded "Antrag erstmals nach Beschränkung" 3 11 } }] } c.id],
  demo "VERTEILUNG-SCHUTZ-OHNE-LOESCHUNG" "Die bindende und rechtzeitig beantragte Erklärung ist vor der Beschränkung geschützt. Der abschließende Löschungsvorgang liegt noch nicht vor."
    [allocationProtectionRule planProtected { cProtected with instrument := { releaseAtC with deletion := absent } },
      allocationLimitRule { planProtected with allocations := [allocA, { cProtected with instrument := {
      releaseAtC with deletion := absent } }] } c.id]]

def package : Package := {
  id := "mortgage-on-multiple-parcels"
  title := "Zuschreibung, Rang und Gesamthypothek (§§ 1131–1132 BGB)"
  cases := examples
}

end GermanLegalLean.BGB.MortgageOnMultipleParcels
