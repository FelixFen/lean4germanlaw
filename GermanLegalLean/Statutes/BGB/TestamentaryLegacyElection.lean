import GermanLegalLean.Statutes.BGB.TestamentaryLegacyDeferredRecipient

namespace GermanLegalLean.BGB.TestamentaryLegacyElection

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyDeferredRecipient (AccrualBasis)
open TestamentaryLegacyProcurement (observedThrough)

abbrev barSource := "bgb.2180.1.1.prior-acceptance-bars-renunciation"
abbrev recipientSource := "bgb.2180.2.1.declaration-to-the-burdened-person"
abbrev openingSource := "bgb.2180.2.2.declaration-only-after-inheritance-opening"
abbrev conditionSource := "bgb.2180.2.2.conditional-declaration-invalid"
abbrev termSource := "bgb.2180.2.2.termed-declaration-invalid"
abbrev splitSource := "bgb.2180.3.1.corresponding-section-1950-against-partial-election"
abbrev inheritanceSource := "bgb.2180.3.1.corresponding-section-1952-1-inheritance-of-renunciation-right"
abbrev fractionalSource := "bgb.2180.3.1.corresponding-section-1952-3-coheir-fraction"
abbrev absenceSource := "bgb.2180.3.1.corresponding-section-1953-1-renouncer-deemed-not-to-have-acquired"
abbrev replacementSource := "bgb.2180.3.1.corresponding-section-1953-2-replacement-and-initial-effective-date"

private abbrev burdenSource := "bgb.2147.1.eligible-legacy-burden"
private abbrev deliverySource := "bgb.130.1.1.absence-and-receipt"
private abbrev partialInvalidRef := "bgb.1950.2.partial-decision-invalid"
private abbrev inheritedRef := "bgb.1952.1.1.inheritable-renunciation-right"
private abbrev inheritedFractionRef := "bgb.1952.3.1.successor-share"
private abbrev originalAbsentRef := "bgb.1953.1.1.devolution-deemed-not-to-occur"
private abbrev replacementRef := "bgb.1953.2.1.heir-as-if-renouncer-predeceased"
private abbrev effectiveRef := "bgb.1953.2.1.effect-at-death"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

structure ElectionKey where
  scope : ScopeKey
  original : String
  deriving BEq, Repr

structure ElectiveGift where
  legacy : Legacy
  original : String
  lawfulDesignationAndPersonalEligibility : Evidence := .unknown
  deriving Repr

def ElectiveGift.key (g : ElectiveGift) : ElectionKey := ⟨g.legacy.scope.key, g.original⟩

def ElectiveGift.guard (g : ElectiveGift) (refs : List String) : Guard := .all [g.legacy.guard refs,
  .check "Die als ursprünglich bedachte Person ist bezeichnet" !g.original.isEmpty,
  premise "Rechtlich erhebliche Zuwendung und Stellung des ursprünglich Bedachten sind für diesen Ausschnitt festgestellt"
    g.lawfulDesignationAndPersonalEligibility refs]

inductive Choice where
  | acceptance | renunciation
  deriving BEq, Repr

structure Fraction where
  numerator : Nat
  denominator : Nat
  deriving BEq, Repr

private def Fraction.proper (p : Fraction) : Bool := 0 < p.numerator && p.numerator < p.denominator

private def Fraction.sameShare (p q : Fraction) : Bool :=
  p.proper && q.proper && p.numerator * q.denominator == q.numerator * p.denominator

inductive Extent where
  | whole | part (share : Fraction)
  | unknown | disputed
  deriving Repr

inductive InheritedShare where
  | sole (legallyEstablished : Evidence)
  | coheir (fraction : Fraction) (exactFractionLegallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure Succession where
  key : ElectionKey
  successor : String
  originalDied : Observed := {}
  rightStillOpenAtOriginalsDeath : Evidence := .unknown
  isHeirOfThisOriginal : Evidence := .unknown
  share : InheritedShare := .unknown
  deriving Repr

def Succession.inherited (s : Succession) (g : ElectiveGift) (who : String) (asOf : Tick) : Guard :=
  let refs := [inheritanceSource, inheritedRef]
  if s.key != g.key || s.successor != who || who.isEmpty || who == g.original then
    missing "Erbenstellung und Ausschlagungsrecht gehören zu diesem ursprünglich Bedachten, Vermächtnis und erklärenden Erben" refs
  else .all [g.guard refs,
    observedThrough s.originalDied "Der ursprünglich Bedachte ist bis zu diesem Zeitpunkt verstorben" asOf refs,
    (match s.originalDied.occurred, s.originalDied.time with
     | .yes, some d => if d == g.key.scope.fall then missing "Zeitliche Reihenfolge beider Erbfälle bei gleicher Marke" refs
       else .check "Der Tod des Bedachten liegt nach dem ursprünglichen Erbfall" (g.key.scope.fall < d)
     | _, _ => missing "Todeszeit der ursprünglich bedachten Person" refs),
    premise "Die ursprünglich bedachte Person hatte bei ihrem Tod noch das Ausschlagungsrecht in diesem Umfang"
      s.rightStillOpenAtOriginalsDeath refs,
    premise "Die bezeichnete Person ist Erbe der ursprünglich bedachten Person"
      s.isHeirOfThisOriginal refs]

inductive ActorBasis where
  | original (effectivelyAttributedToOriginal : Evidence)
  | successor (succession : Succession)
  | unknown | disputed
  deriving Repr

structure Declaration where
  key : ElectionKey
  id : String
  actor : String
  to : String
  choice : Choice
  extent : Extent
  authority : ActorBasis
  uttered : Observed := {}
  received : Observed := {}
  orderedWhenSameMark : Evidence := .unknown
  legalReceiptOfThisDeclaration : Evidence := .unknown
  condition : Evidence := .unknown
  term : Evidence := .unknown
  otherLegallyRelevantRequirements : Evidence := .unknown
  bearerAtReceipt : Option TestamentaryLegacyAllocation.Burden.Facts := none
  deriving Repr

private def Declaration.assigned (d : Declaration) (g : ElectiveGift) : Bool :=
  d.key == g.key && !d.id.isEmpty && !d.actor.isEmpty

def Declaration.afterOpening (d : Declaration) (g : ElectiveGift) : Guard :=
  let refs := [openingSource]
  if !d.assigned g then missing "Abgabeakt ist diesem Vermächtnis und der erklärenden Person zugeordnet" refs
  else match d.uttered.occurred, d.uttered.time with
    | .yes, some time => .all [g.legacy.scope.gift.guard refs,
        observedThrough d.uttered "Die Erklärung ist abgegeben" g.legacy.scope.asOf refs,
        if time == g.key.scope.fall then missing "Reihenfolge der Abgabe nach Erbfall bei gleicher Zeitmarke" refs
        else .check "Die konkrete Abgabe erfolgte nach dem Erbfall" (g.key.scope.fall < time)]
    | .no, _ => premise "Die Erklärung ist abgegeben" .no refs
    | .disputed, _ => controversial "Abgabe der Erklärung ist streitig" refs
    | _, _ => missing "Abgabe und ihr Zeitpunkt sind belegt" refs

def Declaration.receivedByBearer (d : Declaration) (g : ElectiveGift) : Guard :=
  let refs := [recipientSource, burdenSource, deliverySource]
  if !d.assigned g || d.to.isEmpty then missing "Erklärung und bezeichnete empfangende Person sind zugeordnet" refs
  else match d.received.occurred, d.received.time, d.bearerAtReceipt with
    | .yes, some time, some bearer =>
      if bearer.legacy.scope.key != g.key.scope || bearer.legacy.scope.asOf != time then
        missing "Beschwerter ist für dieses Vermächtnis und genau zum Zugang der Erklärung bestimmt" refs
      else
        let assignment := bearer.burdened
        if !assignment.established then assignment
        else .all [assignment,
          .check "Adressat ist der für diesen Ausschnitt beim Zugang festgestellte Beschwerte" (d.to == bearer.holder),
          observedThrough d.received "Der Zugang dieser Erklärung beim Beschwerten ist beobachtet" g.legacy.scope.asOf refs,
          premise "Gerade diese Erklärung ist dem festgestellten Beschwerten rechtlich zugegangen"
            d.legalReceiptOfThisDeclaration refs,
          match d.uttered.occurred, d.uttered.time with
          | .yes, some issued =>
            if issued == time then premise "Reihenfolge von Abgabe und Zugang mit derselben Zeitmarke ist geklärt"
              d.orderedWhenSameMark refs
            else .check "Zugang liegt nach der festgestellten Abgabe" (issued < time)
          | _, _ => missing "Belegte Abgabe ist zeitlich zum Zugang zugeordnet" refs]
    | .no, _, _ => premise "Erklärung ist zugegangen" .no refs
    | .disputed, _, _ => controversial "Zugang beim Beschwerten ist streitig" refs
    | _, _, _ => missing "Zugang, Zeitpunkt und Beschwertenstellung für die Erklärung sind belegt" refs

private def Declaration.restriction (d : Declaration) (g : ElectiveGift) (timed : Bool) : Guard :=
  let refs := if timed then [termSource] else [conditionSource]
  if !d.assigned g then missing "Inhalt der konkret bezeichneten Erklärung ist festgestellt" refs
  else .all [observedThrough d.uttered "Abgabe der konkret geprüften Erklärung" g.legacy.scope.asOf refs,
    if timed then premise "Die Erklärung steht unter einer Zeitbestimmung" d.term refs
    else premise "Die Erklärung steht unter einer Bedingung" d.condition refs]

private def Declaration.actorGuard (d : Declaration) (g : ElectiveGift) : Guard :=
  let refs := [recipientSource, inheritanceSource]
  match d.authority with
  | .original attributed => .all [.check "Erklärende Position ist diejenige des ursprünglich Bedachten" (d.actor == g.original),
      premise "Die Erklärung ist dem ursprünglich Bedachten rechtlich als eigene Entscheidung zuzurechnen" attributed refs]
  | .successor s =>
    match d.uttered.occurred, d.uttered.time with
    | .yes, some time => s.inherited g d.actor time
    | _, _ => missing "Die Übertragung der Entscheidungsbefugnis lag bei Abgabe dieser Erklärung vor" refs
  | .unknown => missing "Eigene oder ererbte Entscheidungsbefugnis für diese Zuwendung" refs
  | .disputed => controversial "Entscheidungsbefugnis für diese Zuwendung ist streitig" refs

private def Declaration.fractionPermitted (d : Declaration) : Guard :=
  let refs := [fractionalSource, inheritedFractionRef]
  match d.extent, d.choice, d.authority with
  | .part claimed, .renunciation, .successor succession =>
    match succession.share with
    | .coheir expected established =>
      if established == .yes then .all [premise "Die Person ist einer von mehreren Erben mit genau bestimmtem Erbteil" .yes refs,
        .check "Ausgeschlagener Teil entspricht rechnerisch genau dem Erbteil des Erklärenden" (claimed.sameShare expected)]
      else if established == .disputed then controversial "Größe oder Bestand des maßgeblichen Erbteils sind streitig" refs
      else missing "Der durch den Erbteil gedeckte Ausschlagungsumfang ist belegt" refs
    | .sole established => if established == .yes then .bottom else missing "Vorliegen mehrerer Erben ist geklärt" refs
    | .unknown => missing "Mehrere Erben und der konkrete Anteil sind festgestellt" refs
    | .disputed => controversial "Stellung oder Anteile der Erben sind streitig" refs
  | .part _, .renunciation, .unknown => missing "Ob ein entsprechender Miterbenanteil ausgeschlagen wurde" refs
  | .part _, .renunciation, .disputed => controversial "Miterbenstellung und Umfang sind streitig" refs
  | _, _, _ => .bottom

private def Declaration.allowsExtent (d : Declaration) : Guard :=
  let refs := [splitSource, partialInvalidRef]
  match d.extent with
  | .whole =>
    match d.authority with
    | .successor s => match s.share with
      | .sole e => premise "Dem Alleinerben steht die Entscheidung über den ganzen Umfang zu" e refs
      | .coheir _ e => if e == .yes then premise "Der einzelne Miterbe darf den ganzen Umfang im Alleingang entscheiden" .no refs
        else missing "Entscheidung über den ganzen Umfang ist nach ererbter Rechtsstellung erlaubt" refs
      | .unknown => missing "Umfang der ererbten Entscheidungsbefugnis ist festgestellt" refs
      | .disputed => controversial "Umfang der ererbten Entscheidungsbefugnis ist streitig" refs
    | _ => .top
  | .part _ => d.fractionPermitted
  | .unknown => missing "Ob die Erklärung die ganze Zuwendung oder nur einen Teil erfasst" refs
  | .disputed => controversial "Umfang der erklärten Annahme oder Ausschlagung ist streitig" refs

def Declaration.partialInvalid (d : Declaration) (g : ElectiveGift) : Guard :=
  let refs := [splitSource, partialInvalidRef]
  if !d.assigned g then missing "Die Erklärung eines Teilumfangs ist gerade diesem Vermächtnis zugeordnet" refs
  else match d.extent with
    | .part _ => .all [observedThrough d.uttered "Abgabe einer auf einen Teil beschränkten Erklärung" g.legacy.scope.asOf refs,
        .deny d.fractionPermitted]
    | .whole => .bottom
    | .unknown => missing "Ob die erklärte Wahl auf einen Teil beschränkt ist" refs
    | .disputed => controversial "Umfang der erklärten Wahl ist streitig" refs

def Declaration.form (d : Declaration) (g : ElectiveGift) : Guard := .all [g.guard [recipientSource],
  d.afterOpening g, d.receivedByBearer g, d.actorGuard g, d.allowsExtent,
  .deny (d.restriction g false), .deny (d.restriction g true),
  premise "Sonstige Voraussetzungen dieses Erklärungsakts sind geprüft, insbesondere die fortbestehende Befugnis abgesehen von früherer Annahme"
    d.otherLegallyRelevantRequirements [recipientSource]]

structure PriorEntry where
  declaration : Declaration
  concernsTheSameElectiveRightInThisExtent : Evidence := .unknown
  strictlyEarlierWhenSameMark : Evidence := .unknown
  deriving Repr

structure History where
  key : ElectionKey
  consideredRenunciation : String
  through : Tick
  acceptances : List PriorEntry := []
  noOtherEarlierAcceptance : Evidence := .unknown
  deriving Repr

private def PriorEntry.precedes (p : PriorEntry) (d : Declaration) (g : ElectiveGift) (t : Tick) : Guard :=
  let refs := [barSource]
  let a := p.declaration
  if a.key != g.key || a.id == d.id || (a.actor != g.original && a.actor != d.actor) || a.choice != .acceptance then .bottom
  else .all [a.form g,
    premise "Die frühere Annahme betrifft dasselbe Wahlrecht in diesem Umfang"
      p.concernsTheSameElectiveRightInThisExtent refs,
    match a.received.occurred, a.received.time with
    | .yes, some earlier => if earlier == t then premise "Die frühere Annahme ging der Ausschlagung bei gleicher Zeitmarke voraus"
        p.strictlyEarlierWhenSameMark refs
      else .check "Die Annahme wurde vor der konkreten Ausschlagung wirksam erklärt" (earlier < t)
    | _, _ => missing "Rechtlich maßgeblicher Zugang der möglichen früheren Annahme ist datiert" refs]

def History.earlierAcceptance (h : History) (d : Declaration) (g : ElectiveGift) : Guard :=
  let refs := [barSource]
  if h.key != g.key || h.consideredRenunciation != d.id || d.received.occurred != .yes ||
      d.received.time != some h.through || g.legacy.scope.asOf < h.through then
    missing "Annahmegeschichte gehört zur bezeichneten Ausschlagung und zu ihrem Wirkungszeitpunkt" refs
  else
    let relevant := h.acceptances.filter (fun entry => entry.declaration.key == g.key && entry.declaration.choice == .acceptance &&
      (entry.declaration.actor == g.original || entry.declaration.actor == d.actor))
    let records := (relevant.map (·.declaration.id)).eraseDups
    let candidates := records.map fun id =>
      match relevant.filter (·.declaration.id == id) with
      | [a] => a.precedes d g h.through
      | _ => controversial "Mehrere Akten betreffen dieselbe mögliche frühere Annahme" refs
    .any (candidates ++ [premise "Eine weitere frühere Annahme dieses Wahlrechts bleibt zu prüfen"
      (match h.noOtherEarlierAcceptance with | .yes => .no | .disputed => .disputed | _ => .unknown) refs])

structure SubstituteReview where
  key : ElectionKey
  byRenunciation : String
  person : String
  wouldTakeIfOriginalHadPredeceasedInThisExtent : Evidence := .unknown
  deriving Repr

structure Facts where
  grant : ElectiveGift
  declaration : Declaration
  earlier : Option History := none
  originalAccrual : Option AccrualBasis := none
  replacement : Option SubstituteReview := none

private def Facts.previous (f : Facts) : Guard :=
  match f.earlier with
  | some h => h.earlierAcceptance f.declaration f.grant
  | none => missing "Ob der Ausschlagung eine wirksame Annahme in demselben Umfang vorausging" [barSource]

def Facts.accepted (f : Facts) : Guard := .all [f.declaration.form f.grant,
  .check "Die erklärte betroffene Wahl ist Annahme" (f.declaration.choice == .acceptance)]

def Facts.barred (f : Facts) : Guard := .all [f.grant.guard [barSource],
  .check "Die erklärte betroffene Wahl ist Ausschlagung"
    (f.declaration.assigned f.grant && f.declaration.choice == .renunciation), f.previous]

def Facts.renounced (f : Facts) : Guard := .all [f.declaration.form f.grant,
  .check "Die erklärte betroffene Wahl ist Ausschlagung" (f.declaration.choice == .renunciation), .deny f.previous]

def Facts.inheritedRight (f : Facts) : Guard :=
  if !f.declaration.assigned f.grant then missing "Prüfung des ererbten Rechts gehört zu dieser Zuwendung" [inheritanceSource]
  else match f.declaration.authority, f.declaration.uttered.occurred, f.declaration.uttered.time with
    | .successor s, .yes, some time => .all [
        observedThrough f.declaration.uttered "Prüfung des ererbten Rechts gehört zum bewerteten Zeitraum"
          f.grant.legacy.scope.asOf [inheritanceSource],
        s.inherited f.grant f.declaration.actor time]
    | .original _, _, _ => .bottom
    | _, _, _ => missing "Übergegangenes Wahlrecht und rechtlich einschlägiger Prüfzeitpunkt" [inheritanceSource]

def Facts.heirsShareRenunciation (f : Facts) : Guard := .all [f.renounced, f.inheritedRight, f.declaration.fractionPermitted]

private def Facts.initialDate (f : Facts) : Option Tick := do
  let basis ← f.originalAccrual
  if basis.inScope f.grant.legacy && basis.person == some f.grant.original then basis.time else none

def Facts.successorSelected (f : Facts) : Guard := .all [f.renounced,
  match f.replacement with
  | some r =>
    if r.key != f.grant.key || r.byRenunciation != f.declaration.id || r.person.isEmpty || r.person == f.grant.original then
      missing "Nachrücken gehört zu dieser Ausschlagung und demselben Umfang der Zuwendung" [replacementSource]
    else premise "Die bezeichnete Person wäre im geprüften Umfang zum Zuge gekommen, wenn der Bedachte den Erbfall nicht erlebt hätte"
      r.wouldTakeIfOriginalHadPredeceasedInThisExtent [replacementSource, replacementRef]
  | none => missing "Person und Rechtsgrund eines Nachrückens im geprüften Ausschnitt" [replacementSource]]

def Facts.successorAccrues (f : Facts) : Guard := .all [f.successorSelected,
  if f.initialDate.isSome then .top else
    missing "Zeitpunkt, in dem das Vermächtnis ohne die Ausschlagung angefallen wäre" [replacementSource, effectiveRef]]

def Facts.rules (f : Facts) : List (Branch String) :=
  let l := f.grant.legacy
  let subject := l.scope.subject ++ " · " ++ f.declaration.id
  let issued := f.declaration.uttered.time
  let received := f.declaration.received.time
  let named := f.replacement.map (·.person) |>.getD "offen"
  [report "2180-received-by-the-burdened-person" subject
     "Für die erklärte Wahl ist der Zugang beim konkret Beschwerten zugeordnet."
     [recipientSource, burdenSource, deliverySource] (f.declaration.receivedByBearer f.grant) received,
   report "2180-declaration-issued-after-opening" subject
     "Die Abgabe der konkreten Erklärung erfolgte nach dem Erbfall."
     [openingSource] (f.declaration.afterOpening f.grant) issued,
   report "2180-conditional-declaration-invalid" subject
     "Die konkret erklärte Wahl ist wegen der gesetzten Bedingung unwirksam."
     [conditionSource] (f.declaration.restriction f.grant false) issued,
   report "2180-termed-declaration-invalid" subject
     "Die konkret erklärte Wahl ist wegen der Zeitbestimmung unwirksam."
     [termSource] (f.declaration.restriction f.grant true) issued,
   report "2180-acceptance-bars-the-later-renunciation" subject
     "Eine wirksame frühere Annahme nimmt dem Erklärenden das Recht zu dieser Ausschlagung."
     [barSource] f.barred received,
   report "2180-effective-acceptance" subject "Die konkret zugeordnete Annahme ist wirksam."
     [recipientSource, openingSource, conditionSource, termSource] f.accepted received,
   report "2180-effective-renunciation" subject "Die konkret zugeordnete Ausschlagung ist wirksam."
     [recipientSource, openingSource, barSource] f.renounced received,
   report "2180-partial-election-invalid" subject
     "Die Erklärung ist wegen ihrer Beschränkung auf einen Teil nach der entsprechenden Vorschrift unwirksam."
     [splitSource, partialInvalidRef] (f.declaration.partialInvalid f.grant) issued,
   report "2180-decision-right-inherited" subject "Das noch bestehende Ausschlagungsrecht ist auf den bezeichneten Erben übergegangen."
     [inheritanceSource, inheritedRef] f.inheritedRight
     (match f.declaration.authority with | .successor s => s.originalDied.time | _ => none),
   report "2180-coheir-renounces-his-inherited-fraction" subject
     "Der Miterbe kann den seinem Erbteil entsprechenden Teil wirksam ausschlagen."
     [fractionalSource, inheritedFractionRef] f.heirsShareRenunciation received,
   report "2180-vesting-in-renouncer-deemed-not-to-have-occurred" subject
     "Für den wirksam ausgeschlagenen Umfang gilt der Anfall an den Ausschlagenden als nicht erfolgt."
     [absenceSource, originalAbsentRef] f.renounced f.initialDate,
   report "2180-successor-determined-as-if-the-original-had-predeceased" subject
     s!"Die Ausfallprüfung weist {named} als Person aus, der der ausgeschlagene Umfang zufällt."
     [replacementSource, replacementRef] f.successorSelected,
   report "2180-replacement-uses-the-original-effective-date" subject
     s!"Für {named} gilt der Anfall im nachrückenden Umfang zum ursprünglich maßgeblichen Anfallstichtag."
     [replacementSource, effectiveRef] f.successorAccrues f.initialDate]

namespace Examples

open TestamentaryLegacyClaimsAndSubstitution.Examples (legacy)
open TestamentaryLegacyAllocation.Burden (DirectionCheck)
open TestamentaryDesignations.Timing (Trigger)

private def grant (id : String) : ElectiveGift := ⟨legacy id "Werkstattvermächtnis", "Pia", .yes⟩
private def bearer (g : ElectiveGift) (atTime : Tick) : TestamentaryLegacyAllocation.Burden.Facts :=
  let s := g.legacy.scope
  let w := s.gift.will
  let timed := {w with review := {w.review with asOf := atTime}}
  let l := {g.legacy with scope := {s with gift := {s.gift with will := timed}}}
  let direction : DirectionCheck := ⟨s.key, "Das Testament enthält keine davon abweichende Vorschrift", .yes⟩
  ⟨l, "Jan", ⟨s.key, "Jan", .heir, atTime, .yes⟩, .noOtherInstruction direction⟩

private def declaration (g : ElectiveGift) (id : String) (c : Choice) (issuance receipt : Tick) : Declaration := {
  key := g.key, id, actor := g.original, to := "Jan", choice := c, extent := .whole, authority := .original .yes,
  uttered := Observed.at issuance, received := Observed.at receipt, legalReceiptOfThisDeclaration := .yes,
  condition := .no, term := .no, otherLegallyRelevantRequirements := .yes, bearerAtReceipt := some (bearer g receipt) }

private def openingOrLater (g : ElectiveGift) (later : Bool) : AccrualBasis :=
  let key := g.key.scope
  let term : Trigger := ⟨"Verfahren T6 beendet", key.will, key.clause, .suspensiveCondition, Observed.at 45, .yes, .unknown⟩
  let start := if later then TestamentaryDesignations.Timing.ClauseTiming.trigger term else .withoutRelevantDeferral .yes
  let f : TestamentaryLegacyClaimAccrual.Facts := ⟨g.legacy, .direct .yes,
    ⟨key, g.original, g.legacy.scope.asOf, .determinedAtOpening .yes⟩,
    ⟨key, g.legacy.scope.asOf, start, .yes⟩, .yes, none⟩
  .initial f (if later then .condition else .opening)

private def decision (id : String) (c : Choice := .renunciation) (later : Bool := false) : Facts :=
  let g := grant id
  let d := declaration g "Erklärung V8" c 36 37
  ⟨g, d, some ⟨g.key, d.id, 37, [], .yes⟩, some (openingOrLater g later),
    some ⟨g.key, d.id, "Nora", .yes⟩⟩

private def prior (f : Facts) (received := 34) : Facts :=
  let a : PriorEntry := ⟨declaration f.grant "Annahme A7" .acceptance 32 received, .yes, .unknown⟩
  { f with earlier := some ⟨f.grant.key, f.declaration.id, 37, [a], .yes⟩ }

private def contradictoryPrior (f : Facts) : Facts :=
  let a : PriorEntry := ⟨declaration f.grant "Annahme A7" .acceptance 32 34, .yes, .unknown⟩
  let contrary := { a with declaration := { a.declaration with legalReceiptOfThisDeclaration := .no } }
  { f with earlier := some ⟨f.grant.key, f.declaration.id, 37, [a, contrary], .yes⟩ }

private def byCoheir (f : Facts) (share : Fraction := ⟨1, 2⟩) : Facts :=
  let inherited : Succession := ⟨f.grant.key, "Jo", Observed.at 33, .yes, .yes, .coheir ⟨2, 4⟩ .yes⟩
  { f with declaration := { f.declaration with actor := "Jo", authority := .successor inherited, extent := .part share } }

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem prior_acceptance_and_receipt_at_the_right_person_are_distinct :
    let f := decision "1"
    let successor := prior f
    let wronglyAddressed := { f with declaration := { f.declaration with to := "Fremde Empfängerin" } }
    let unverified := { f with earlier := none }
    let ambiguous := prior f 37
    let contradictory := contradictoryPrior f
    let reversed := { contradictory with earlier := contradictory.earlier.map fun (h : History) =>
      { h with acceptances := h.acceptances.reverse } }
    f.renounced.established = true ∧ successor.barred.established = true ∧
    successor.renounced.established false = true ∧ wronglyAddressed.renounced.established false = true ∧
    openGuard unverified.renounced ∧ openGuard ambiguous.renounced ∧
    openGuard contradictory.barred ∧ openGuard contradictory.renounced ∧ openGuard reversed.barred ∧
    (contradictory.renounced.gaps.any (·.evidence == .disputed)) = true := by decide

theorem declaration_after_opening_and_unconditional_form_do_not_depend_on_accrual_already_happening :
    let f := decision "2" .renunciation true
    let before := { f with declaration := {f.declaration with uttered := Observed.at 29} }
    let conditioned := { f with declaration := {f.declaration with condition := .yes} }
    let termed := { f with declaration := {f.declaration with term := .yes} }
    f.renounced.established = true ∧ f.initialDate = some 45 ∧
    before.renounced.established false = true ∧ conditioned.renounced.established false = true ∧
    termed.renounced.established false = true := by decide

theorem partial_election_and_the_known_heirs_matching_fraction_have_separate_paths :
    let acceptance := decision "3" .acceptance
    let divided := { acceptance with declaration := {acceptance.declaration with extent := .part ⟨1, 2⟩} }
    let inherited := byCoheir (decision "4")
    let other := byCoheir (decision "5") ⟨1, 3⟩
    let rightEnded := match inherited.declaration.authority with
      | .successor s =>
        let ended := { s with rightStillOpenAtOriginalsDeath := .no }
        { inherited with declaration := { inherited.declaration with authority := .successor ended } }
      | _ => inherited
    divided.accepted.established false = true ∧
    (divided.declaration.partialInvalid divided.grant).established = true ∧
    inherited.inheritedRight.established = true ∧ inherited.heirsShareRenunciation.established = true ∧
    other.heirsShareRenunciation.established false = true ∧
    (other.declaration.partialInvalid other.grant).established = true ∧
    rightEnded.inheritedRight.established false = true := by decide

theorem replacement_depends_on_actual_renunciation_and_the_original_vesting_date :
    let f := decision "6" .renunciation true
    let absentDate := { f with originalAccrual := none }
    let no := prior f
    let wrong := { f with replacement := f.replacement.map fun (r : SubstituteReview) => {r with byRenunciation := "Andere Erklärung"} }
    f.successorAccrues.established = true ∧ f.initialDate = some 45 ∧ absentDate.successorSelected.established = true ∧
    openGuard absentDate.successorAccrues ∧ no.successorAccrues.established false = true ∧ openGuard wrong.successorSelected := by decide

private def demo (f : Facts) (description : String) : PackageCase :=
  ⟨f.grant.key.scope.caseId, description, f.rules, some f.grant.legacy.scope.asOf, [], []⟩

def cases : List PackageCase := [
  demo (decision "V2180-annahme-gegenueber-beschwertem" .acceptance)
    "Pia erklärt die Annahme nach dem Erbfall. Ihre Erklärung geht dem zu diesem Zeitpunkt geprüften Beschwerten Jan zu.",
  demo (prior (decision "V2180-fruehere-annahme-sperrt-ausschlagung"))
    "Pias Annahme geht Jan wirksam zu. Ihre spätere Ausschlagung desselben Vermächtnisses ist gesperrt.",
  demo (let f := decision "V2180-andere-empfaengerin"
    { f with declaration := {f.declaration with to := "Andere Empfängerin"} })
    "Die Erklärung erreicht eine andere Person als den für den Zugang geprüften Beschwerten.",
  demo (let f := decision "V2180-abgabe-vor-erbfall-zugang-danach"
    { f with declaration := {f.declaration with uttered := Observed.at 29} })
    "Die Abgabe lag vor dem Erbfall. Der erst nach dem Erbfall erfolgte Zugang beseitigt das Abgabehindernis nicht.",
  demo (let f := decision "V2180-bedingte-und-befristete-erklaerung"
    { f with declaration := {f.declaration with condition := .yes, term := .yes} })
    "Die Erklärung enthält eine Bedingung und eine Zeitbestimmung. Jede ist ein eigener Unwirksamkeitsgrund.",
  demo (let f := decision "V2180-teilannahme-unwirksam" .acceptance
    { f with declaration := {f.declaration with extent := .part ⟨1, 2⟩} })
    "Die ursprünglich Bedachte nimmt lediglich eine Hälfte des einen Vermächtnisses an.",
  demo (byCoheir (decision "V2180-miterbe-schlaegt-seinen-anteil-aus"))
    "Jo erbt das noch ausübbare Ausschlagungsrecht mit einem Erbteil von zwei Vierteln. Er schlägt die rechnerisch gleiche Hälfte aus.",
  demo (byCoheir (decision "V2180-miterbe-schlaegt-fremden-anteil-aus") ⟨1, 3⟩)
    "Jos Erbteil entspricht der Hälfte. Die erklärte Ausschlagung nur eines Drittels ist unwirksam.",
  demo (decision "V2180-ausschlagung-vor-anfall-und-nachruecken" .renunciation true)
    "Die Ausschlagung wird nach dem Erbfall und vor dem späteren Anfall wirksam. Nora wird zum ursprünglichen späteren Anfallstichtag berücksichtigt.",
  demo (let f := decision "V2180-fruehere-annahme-ungeklaert"
    { f with earlier := none })
    "Die Erklärung ist zugegangen. Eine mögliche frühere Annahme ist noch ungeprüft.",
  demo (contradictoryPrior (decision "V2180-widerspruechliche-akten-zur-selben-annahme"))
    "Zur gleichen früheren Erklärung liegen einander widersprechende Zugangsakten vor. Die Sperre der Ausschlagung bleibt streitig."
]

end Examples

def package : Package := ⟨"testamentary-legacy-election",
  "Annahme, Ausschlagung und ihre Wirkungen beim Vermächtnis (§ 2180 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyElection
