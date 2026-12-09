import GermanLegalLean.Statutes.BGB.TestamentaryLegacyClaimsAndSubstitution

namespace GermanLegalLean.BGB.TestamentaryLegacyClaimAccrual

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryDesignations.Timing (ClauseTiming TriggerKind)
open TestamentaryLegacyClaimsAndSubstitution

abbrev claimSource := "bgb.2174.1.personal-performance-claim-against-burdened-person"
abbrev openingSource := "bgb.2176.1.performance-claim-accrues-at-opening"
abbrev reservationSource := "bgb.2176.1.accrual-preserves-the-right-to-renounce"
abbrev conditionSource := "bgb.2177.1.accrual-when-the-later-suspensive-condition-occurs"
abbrev termSource := "bgb.2177.1.accrual-when-the-later-initial-term-arrives"
private abbrev laterRecipientSource := "bgb.2178.1.later-person-accrual-reference"
private abbrev burdenSource := "bgb.2147.1.eligible-legacy-burden"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def controversial (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (refs : List String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, refs.eraseDups, subject, outcome, g, if g.established then time else none⟩

inductive Basis where
  | direct (legallyAssignedPerformance : Evidence)
  | substitutedObject (f : PaymentSubstitute.Facts)
  | substitutedMoney (f : PaymentSubstitute.Facts)
  | preservedAfterMerger (f : Merger.Facts)
  | unknown | disputed
  deriving Repr

private def matchingLegacy (candidate actual : Legacy) : Bool :=
  candidate.scope.key == actual.scope.key && candidate.scope.asOf == actual.scope.asOf

def Basis.qualified (s : Basis) (l : Legacy) : Guard :=
  let refs := [claimSource]
  let wrong := missing "Die Rechtsgrundlage der Leistung betrifft genau dieselbe Klausel, denselben Umfang und denselben Fallstand" refs
  match s with
  | .direct e => premise "Die Leistung ist im genauen Umfang der bezeichneten Zuwendung rechtlich bestimmt" e refs
  | .substitutedObject f => if matchingLegacy f.claim.legacy l then f.objectIncluded else wrong
  | .substitutedMoney f => if matchingLegacy f.claim.legacy l then f.moneyIncluded else wrong
  | .preservedAfterMerger f => if matchingLegacy f.legacy l then f.retainedForLegacy else wrong
  | .unknown => missing "Konkrete Leistung aus der zugewendeten Rechtsposition" refs
  | .disputed => controversial "Einordnung der konkret zugewendeten Rechtsposition ist streitig" refs

private def Basis.description (s : Basis) (l : Legacy) : String :=
  match s with
  | .substitutedObject f => f.objectReplacement?.getD "offen"
  | .substitutedMoney f => f.moneyReplacement?.map (fun n => s!"{n.units} {n.currencyUnit}") |>.getD "offen"
  | _ => l.scope.benefit

inductive RecipientStatus where
  | determinedAtOpening (eligibilityAndIdentity : Evidence)
  | stillUnconceived | determinedByLaterEvent
  | unknown | disputed
  deriving Repr

structure Recipient where
  key : ScopeKey
  person : String
  checkedAt : Tick
  status : RecipientStatus
  deriving Repr

def Recipient.identified (r : Recipient) (l : Legacy) : Guard :=
  let refs := [claimSource, openingSource, laterRecipientSource]
  if r.key != l.scope.key || r.checkedAt != l.scope.asOf || r.person.isEmpty then
    missing "Einzelfallauslegung bestimmt dieselbe bedachte Person für diese Zuwendung" refs
  else match r.status with
    | .determinedAtOpening e => premise
        "Die Person ist beim Erbfall für diesen Ausschnitt als Bedachte bestimmt und erfüllt die persönlichen Voraussetzungen" e refs
    | .stillUnconceived => missing "Anfall für eine beim Erbfall ungezeugte Person erfordert die besondere Prüfung nach § 2178" refs
    | .determinedByLaterEvent => missing "Anfall für eine durch ein späteres Ereignis bestimmte Person erfordert § 2178" refs
    | .unknown => missing "Identität und persönliche Voraussetzungen der bedachten Person beim Erbfall sind geprüft" refs
    | .disputed => controversial "Identität oder persönliche Voraussetzungen der bedachten Person sind streitig" refs

inductive MomentOfAccrual where
  | opening | condition | initialTerm
  deriving BEq, Repr

private def MomentOfAccrual.source : MomentOfAccrual → String
  | .opening => openingSource
  | .condition => conditionSource
  | .initialTerm => termSource

private def MomentOfAccrual.label : MomentOfAccrual → String
  | .opening => "opening"
  | .condition => "condition"
  | .initialTerm => "initial-term"

private def MomentOfAccrual.matches (m : MomentOfAccrual) (k : TriggerKind) : Bool :=
  match m, k with
  | .condition, .suspensiveCondition | .initialTerm, .initialTerm => true
  | _, _ => false

structure TimingReview where
  key : ScopeKey
  assessedAt : Tick
  timing : ClauseTiming
  completeStartingRestrictions : Evidence := .unknown

def TimingReview.context (r : TimingReview) (l : Legacy) (refs : List String) : Guard :=
  if r.key != l.scope.key || r.assessedAt != l.scope.asOf then
    missing "Beginn der Zuwendung ist für dieselbe Klausel, denselben Umfang und denselben Fallstand geprüft" refs
  else if r.completeStartingRestrictions != .yes then
    if r.completeStartingRestrictions == .disputed then controversial "Vollständigkeit der den Beginn regelnden Anordnungen ist streitig" refs
    else missing "Sämtliche für den Anfall maßgeblichen Anfangsvoraussetzungen sind geprüft" refs
  else match r.timing with
    | .trigger trigger =>
      if trigger.will != l.scope.key.will || trigger.clause != l.scope.key.clause || trigger.id.isEmpty then
        missing "Bedingung oder Anfangstermin ist konkret derselben Verfügung zugeordnet" refs
      else if trigger.legallyAppliesToThisGift == .no then
        controversial "Die Akte bezeichnet einen maßgeblichen Anfangsgrund, dessen rechtliche Anwendbarkeit verneint ist" refs
      else .top
    | _ => .top

def TimingReview.pending (r : TimingReview) (l : Legacy) : Guard :=
  let refs := [conditionSource, termSource]
  let context := r.context l refs
  if !context.established then context
  else match r.timing with
    | .trigger trigger => .all [context,
      premise "Die bestimmte aufschiebende Bedingung oder der bestimmte Anfangstermin gilt für diese Zuwendung"
        trigger.legallyAppliesToThisGift refs,
      match trigger.event.occurred, trigger.event.time with
      | .no, _ => premise "Rechtlich erheblicher Anfangsgrund ist bis zum Bewertungszeitpunkt nicht eingetreten" .yes refs
      | .yes, some atTime => if atTime ≤ r.assessedAt then .bottom
        else missing "Tatsächlicher Eintritt des Anfangsgrundes liegt innerhalb des bewerteten Zeitraums" refs
      | .disputed, _ => controversial "Eintritt des rechtlich erheblichen Anfangsgrundes ist streitig" refs
      | _, _ => missing "Eintritt oder Ausstehen des Anfangsgrundes ist für diesen Fallstand festgestellt" refs]
    | .withoutRelevantDeferral e => if e == .yes then .bottom
      else missing "Eine den Beginn regelnde Bedingung oder ein Anfangstermin ist festgestellt" refs
    | .unknown => missing "Ob ein aufschiebender Anfangsgrund vorliegt und noch aussteht" refs
    | .disputed => controversial "Den Beginn regelnde Anordnungen sind streitig" refs

def TimingReview.candidateTime (r : TimingReview) (l : Legacy) (m : MomentOfAccrual) : Option Tick :=
  match m, r.timing with
  | .opening, _ => some l.scope.key.fall
  | mode, .trigger trigger => if mode.matches trigger.kind then trigger.event.time else none
  | _, _ => none

def TimingReview.establishes (r : TimingReview) (l : Legacy) (m : MomentOfAccrual) : Guard :=
  let refs := [m.source]
  let context := r.context l refs
  if !context.established then context
  else if (r.pending l).established then .all [context, .deny (r.pending l)]
  else match m, r.timing with
    | .opening, _ => .all [context, (r.timing.frame l.scope.gift .atDeath refs).guard]
    | mode, .trigger trigger => if mode.matches trigger.kind then
        .all [context, (r.timing.frame l.scope.gift .hypotheticalAtTrigger refs).guard]
      else .bottom
    | _, .withoutRelevantDeferral e => if e == .yes then .bottom
      else missing "Wirksamer späterer Anfangsgrund derselben Zuwendung ist bestimmt" refs
    | _, .unknown => missing "Wirksamer späterer Anfangsgrund derselben Zuwendung ist bestimmt" refs
    | _, .disputed => controversial "Späterer Anfangsgrund derselben Zuwendung ist streitig" refs

structure Facts where
  legacy : Legacy
  subjectMatter : Basis
  recipient : Recipient
  starting : TimingReview
  remainingValidityRequirements : Evidence := .unknown
  bearerAtAccrual : Option TestamentaryLegacyAllocation.Burden.Facts := none

private def Facts.base (f : Facts) (refs : List String) : Guard := .all [f.legacy.guard refs,
  f.recipient.identified f.legacy, f.subjectMatter.qualified f.legacy,
  premise "Sonstige Voraussetzungen der Gültigkeit dieser Zuwendung sind für den Ausschnitt geprüft"
    f.remainingValidityRequirements refs]

def Facts.accrues (f : Facts) (m : MomentOfAccrual) : Guard :=
  .all [f.base [m.source], f.starting.establishes f.legacy m]

def Facts.accrualAt (f : Facts) (m : MomentOfAccrual) : Option Tick :=
  if (f.accrues m).established then f.starting.candidateTime f.legacy m else none

private def Facts.bearer (f : Facts) (m : MomentOfAccrual) : Guard :=
  let refs := [claimSource, burdenSource]
  match f.bearerAtAccrual, f.starting.candidateTime f.legacy m with
  | some b, some atTime =>
    if b.legacy.scope.key != f.legacy.scope.key || b.legacy.scope.asOf != atTime || b.holder.isEmpty then
      missing "Beschwerter ist für genau diese Leistung und den Zeitpunkt ihres Anfalls geprüft" refs
    else b.burdened
  | _, _ => missing "Person des Beschwerten für diese Leistung zum maßgeblichen Anfall" refs

def Facts.performanceClaim (f : Facts) (m : MomentOfAccrual) : Guard := .all [f.accrues m, f.bearer m]

theorem Facts.claim_has_an_assigned_bearer_at_its_accrual (f : Facts) (m : MomentOfAccrual)
    (supported : (f.performanceClaim m).Holds true) :
    ∃ (t : Tick) (b : TestamentaryLegacyAllocation.Burden.Facts),
      f.accrualAt m = some t ∧ f.bearerAtAccrual = some b ∧ b.legacy.scope.asOf = t ∧ b.burdened.Holds true := by
  change (f.accrues m).Holds true ∧ (f.bearer m).Holds true at supported
  obtain ⟨accrued, assigned⟩ := supported
  have affirmed := (Guard.established_iff (f.accrues m) true).2 accrued
  cases atDate : f.starting.candidateTime f.legacy m with
  | none =>
    cases bearer : f.bearerAtAccrual <;>
      simp [Facts.bearer, atDate, bearer, missing, premise, Guard.fact, Guard.Holds] at assigned
  | some t =>
    cases bearer : f.bearerAtAccrual with
    | none => simp [Facts.bearer, atDate, bearer, missing, premise, Guard.fact, Guard.Holds] at assigned
    | some b =>
      by_cases mismatch : (b.legacy.scope.key != f.legacy.scope.key ||
          b.legacy.scope.asOf != t || b.holder.isEmpty) = true
      · simp [Facts.bearer, atDate, bearer, mismatch, missing, premise, Guard.fact, Guard.Holds] at assigned
      · have date : b.legacy.scope.asOf = t := by
          by_cases sameDate : b.legacy.scope.asOf = t
          · exact sameDate
          · have wrongDate : (b.legacy.scope.asOf != t) = true := by simp [sameDate]
            exact False.elim (mismatch (by simp [wrongDate]))
        have burden : b.burdened.Holds true := by
          simpa [Facts.bearer, atDate, bearer, mismatch] using assigned
        exact ⟨t, b, by simp [Facts.accrualAt, affirmed, atDate], rfl, date, burden⟩

def Facts.renunciationUnaffected (f : Facts) : Guard := .any
  ([.opening, .condition, .initialTerm].map f.accrues)

def Facts.notYetAccruedOnDeferral (f : Facts) : Guard :=
  .all [f.base [conditionSource, termSource], f.starting.pending f.legacy]

private def Facts.accrualFinding (f : Facts) (m : MomentOfAccrual) : Branch String :=
  let text := match m with
    | .opening => "Der Anfall der Vermächtnisforderung erfolgt beim Erbfall."
    | .condition => "Der Anfall der Vermächtnisforderung erfolgt beim festgestellten späteren Eintritt der aufschiebenden Bedingung."
    | .initialTerm => "Der Anfall der Vermächtnisforderung erfolgt beim festgestellten späteren Eintritt des Anfangstermins."
  report ("2176-2177-accrual-at-" ++ m.label) f.legacy.scope.subject text [m.source] (f.accrues m) (f.accrualAt m)

private def Facts.claimFinding (f : Facts) (m : MomentOfAccrual) : Branch String :=
  let who := f.bearerAtAccrual.map (·.holder) |>.getD "noch offen"
  let item := f.subjectMatter.description f.legacy
  report ("2174-personal-performance-claim-at-" ++ m.label) f.legacy.scope.subject
    s!"{f.recipient.person} erwirbt gegen {who} den Anspruch auf die bezeichnete Leistung ({item})."
    [claimSource, m.source, burdenSource] (f.performanceClaim m) (f.accrualAt m)

def Facts.rules (f : Facts) : List (Branch String) :=
  let modes := [MomentOfAccrual.opening, .condition, .initialTerm]
  modes.flatMap (fun m => [f.accrualFinding m, f.claimFinding m]) ++
  [report "2176-renunciation-right-unaffected-by-accrual" f.legacy.scope.subject
      "Der Anfall berührt das Recht zur Ausschlagung nicht. Ausübung und Wirkung der Ausschlagung sind gesondert zu prüfen."
      [reservationSource] f.renunciationUnaffected,
   report "2177-conditioned-or-termed-accrual-still-pending" f.legacy.scope.subject
      "Der einschlägige aufschiebende Anfangsgrund ist festgestellt und steht noch aus. Das Vermächtnis ist bis zur Bewertung deshalb noch nicht angefallen."
      [conditionSource, termSource] f.notYetAccruedOnDeferral (some f.legacy.scope.asOf)]

namespace Examples

open TestamentaryLegacyClaimsAndSubstitution.Examples (legacy)
open TestamentaryLegacyAllocation.Burden (DirectionCheck)
open TestamentaryDesignations.Timing (Trigger)

private def ordinary (id : String) : Facts :=
  let l := legacy id "Leistung aus der bezeichneten Zuwendung"
  ⟨l, .direct .yes, ⟨l.scope.key, "Selma", l.scope.asOf, .determinedAtOpening .yes⟩,
    ⟨l.scope.key, l.scope.asOf, .withoutRelevantDeferral .yes, .yes⟩, .yes, none⟩

private def withBearer (f : Facts) (atTime : Tick) : Facts :=
  let s := f.legacy.scope
  let w := s.gift.will
  let datedWill := { w with review := { w.review with asOf := atTime } }
  let datedLegacy := { f.legacy with scope := { s with gift := { s.gift with will := datedWill } } }
  let d : DirectionCheck := ⟨s.key, "Auslegung ergibt keine abweichende Bestimmung für diesen Umfang", .yes⟩
  { f with bearerAtAccrual := some ⟨datedLegacy, "Idris", ⟨s.key, "Idris", .heir, atTime, .yes⟩,
    .noOtherInstruction d⟩ }

private def withTrigger (f : Facts) (k : TriggerKind) (happened : Observed) (ordering : Evidence := .unknown) : Facts :=
  let s := f.legacy.scope
  let trigger : Trigger := ⟨"Aufschiebender Beginn B5", s.key.will, s.key.clause, k, happened, .yes, ordering⟩
  { f with starting := { f.starting with timing := .trigger trigger } }

private def substituted (f : Facts) (extent : Evidence := .yes) : Facts :=
  let value := MortgageEstablishmentAndScope.Money.mk 38500 "Cent"
  let claim : PaymentSubstitute.Claim := ⟨f.legacy, "Valeska", .monetary value, .yes⟩
  let paid : PaymentSubstitute.Performance := ⟨claim.key, "Überweisung N7", "Valeska", "Ella",
    Observed.at 18, .sum value, extent⟩
  let replacement : PaymentSubstitute.Facts := ⟨claim, some paid, none,
    some ⟨claim.key, paid.operation, .sum value, f.legacy.scope.asOf, .yes, .statutoryDoubt⟩⟩
  { f with subjectMatter := .substitutedMoney replacement }

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem the_proved_accrual_date_and_the_bearer_of_the_personal_claim_are_separate :
    let direct := withBearer (ordinary "1") 30
    let laterRole := withBearer (ordinary "2") 52
    let unanswered := ordinary "3"
    let invalid := { direct with remainingValidityRequirements := .no }
    direct.accrualAt .opening = some 30 ∧ (direct.performanceClaim .opening).established = true ∧
    laterRole.accrualAt .opening = some 30 ∧ openGuard (laterRole.performanceClaim .opening) ∧
    unanswered.accrualAt .opening = some 30 ∧ openGuard (unanswered.performanceClaim .opening) ∧
    (invalid.performanceClaim .opening).established false = true := by decide

theorem an_earlier_or_coincident_requirement_uses_opening_and_a_later_one_its_own_time :
    let early := withTrigger (ordinary "4") .suspensiveCondition (Observed.at 22)
    let delayed := withBearer (withTrigger (ordinary "5") .suspensiveCondition (Observed.at 41)) 41
    let waiting := withTrigger (ordinary "6") .suspensiveCondition .absent
    let equality := withTrigger (ordinary "7") .suspensiveCondition (Observed.at 30)
    let exact := withTrigger (ordinary "8") .suspensiveCondition (Observed.at 30) .yes
    early.accrualAt .opening = some 30 ∧ (early.accrues .condition).established false = true ∧
    (delayed.accrues .opening).established false = true ∧ delayed.accrualAt .condition = some 41 ∧
    (delayed.performanceClaim .condition).established = true ∧ waiting.notYetAccruedOnDeferral.established = true ∧
    (waiting.accrues .opening).established false = true ∧ openGuard (equality.accrues .opening) ∧
    openGuard (equality.accrues .condition) ∧ exact.accrualAt .opening = some 30 := by decide

theorem a_later_initial_term_is_not_a_condition_and_does_not_remove_renunciation :
    let termed := withBearer (withTrigger (ordinary "9") .initialTerm (Observed.at 46)) 46
    let stranger := { termed with starting := { termed.starting with key := (ordinary "10").legacy.scope.key } }
    termed.accrualAt .initialTerm = some 46 ∧ (termed.accrues .condition).established false = true ∧
    termed.renunciationUnaffected.established = true ∧ (termed.performanceClaim .initialTerm).established = true ∧
    openGuard (stranger.accrues .initialTerm) := by decide

theorem a_valid_substitute_supports_the_claim_without_an_estate_cash_input :
    let direct := withBearer (ordinary "11") 30
    let proved := substituted direct
    let uncertain := substituted direct .unknown
    let laterPerson := { direct with recipient := { direct.recipient with status := .determinedByLaterEvent } }
    (proved.performanceClaim .opening).established = true ∧
    openGuard (uncertain.performanceClaim .opening) ∧
    openGuard (laterPerson.performanceClaim .opening) := by decide

private def demo (f : Facts) (description : String) : PackageCase :=
  ⟨f.legacy.scope.key.caseId, description, f.rules, some f.legacy.scope.asOf, [], []⟩

def cases : List PackageCase := [
  demo (withBearer (ordinary "V2174-persoenlicher-anspruch-beim-erbfall") 30)
    "Die wirksame Zuwendung hat keinen späteren Anfangsgrund. Selma als Bedachte und Idris als Beschwerter sind dem Zeitpunkt des Anfalls zugeordnet.",
  demo (withBearer (ordinary "V2174-beschwerter-nur-spaeter-beurteilt") 52)
    "Der Anfall beim Erbfall steht fest. Für Idris ist die Rolle nur später beurteilt. Die Zuordnung des Anspruchs bei Anfall bleibt offen.",
  demo (let f := withBearer (ordinary "V2174-wirksamkeitshindernis") 30
    { f with remainingValidityRequirements := .no })
    "Eine sonstige Wirksamkeitsvoraussetzung der konkreten Zuwendung fehlt nachweislich.",
  demo (withTrigger (ordinary "V2176-bedingung-vor-erbfall") .suspensiveCondition (Observed.at 22))
    "Die maßgebliche aufschiebende Bedingung war schon vor dem Erbfall eingetreten. Der Anspruch fällt erst mit dem Erbfall an.",
  demo (withBearer (withTrigger (ordinary "V2177-bedingung-nach-erbfall") .suspensiveCondition (Observed.at 41)) 41)
    "Die bislang aufschiebende Bedingung tritt erst bei t=41 ein. Der Erbfall bleibt t=30. Die Beschwer ist für t=41 belegt.",
  demo (withTrigger (ordinary "V2177-bedingung-steht-bekannt-aus") .suspensiveCondition .absent)
    "Bis zum Bewertungszeitpunkt ist die aufschiebende Bedingung nachweislich noch nicht eingetreten.",
  demo (withTrigger (ordinary "V2177-eintritt-ungewiss") .suspensiveCondition {})
    "Die aufschiebende Bedingung ist bestimmt. Es ist ungeprüft, ob sie erfüllt wurde.",
  demo (withTrigger (ordinary "V2177-erbfall-und-eintritt-gleiche-zeitmarke") .suspensiveCondition (Observed.at 30))
    "Erbfall und Eintritt tragen in der Akte dieselbe Zeitmarke. Die rechtlich maßgebliche Reihenfolge ist offen.",
  demo (withTrigger (ordinary "V2176-bedingung-genau-beim-erbfall") .suspensiveCondition (Observed.at 30) .yes)
    "Die Gleichzeitigkeit des Bedingungseintritts mit dem Erbfall ist ausdrücklich festgestellt. Der Anfall erfolgt beim Erbfall.",
  demo (withBearer (withTrigger (ordinary "V2177-anfangstermin-nach-erbfall") .initialTerm (Observed.at 46)) 46)
    "Der bezeichnete Anfangstermin tritt nachweislich erst nach dem Erbfall ein. Der Anfall lässt das Ausschlagungsrecht unberührt.",
  demo (substituted (withBearer (ordinary "V2174-geldanspruch-nach-vorheriger-erfuellung") 30))
    "Die Ersatzsumme folgt aus der vor dem Erbfall erfüllten Geldforderung. § 2174 verbindet sie mit dem persönlichen Leistungsanspruch.",
  demo (let f := ordinary "V2176-bedachter-spaeter-bestimmbar"
    { f with recipient := { f.recipient with status := .determinedByLaterEvent } })
    "Die Person des Bedachten soll erst nach dem Erbfall bestimmt werden. Die Prüfung dieses Anfalls verlangt § 2178."
]

end Examples

def package : Package := ⟨"testamentary-legacy-claim-accrual",
  "Vermächtnisanspruch und sein Anfall (§§ 2174, 2176 und 2177 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyClaimAccrual
