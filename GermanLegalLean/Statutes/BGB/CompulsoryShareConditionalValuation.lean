import GermanLegalLean.Statutes.BGB.CompulsoryShareAssessment

namespace GermanLegalLean.BGB.CompulsoryShareConditionalValuation

open Std.Internal (Rat mkRat)
open CompulsoryShareBasics (ClaimKey EligibleClaimant LiableHeir QuotaBasis fact gap emit)
open CompulsoryShareAssessment (EstateInventory ValuedPosition)
open PerformanceBreach (Occurrence)

abbrev pendingSource := "bgb.2313.1.1.suspensively-conditioned-right-or-debt-is-omitted-initially"
abbrev resolvingSource := "bgb.2313.1.2.resolutively-conditioned-right-or-debt-is-included-initially"
abbrev adjustmentSource := "bgb.2313.1.3.adjustment-when-the-legal-condition-occurs"
abbrev doubtfulSource := "bgb.2313.2.1.uncertain-insecure-and-doubtful-positions-treated-as-suspensive"
abbrev establishSource := "bgb.2313.2.2.heir-must-establish-uncertain-right-within-proper-administration"
abbrev pursueSource := "bgb.2313.2.2.heir-must-pursue-insecure-right-within-proper-administration"

inductive Direction where
  | right | liability
  deriving BEq, Repr

def Direction.signed (s : Direction) (n : Nat) : Int :=
  match s with | .right => Int.ofNat n | .liability => -(Int.ofNat n)

inductive Kind where
  | suspensive | resolutive | uncertainRight | insecureRight | doubtfulLiability
  | unconditioned | unknown | disputed
  deriving BEq, Repr

def Kind.omits (k : Kind) : Bool :=
  match k with
  | .suspensive | .uncertainRight | .insecureRight | .doubtfulLiability => true
  | _ => false

def Kind.doubtful (k : Kind) : Bool :=
  match k with | .uncertainRight | .insecureRight | .doubtfulLiability => true | _ => false

structure Position where
  claimant : EligibleClaimant
  valuation : ValuedPosition
  direction : Direction
  legalBasis : String
  kind : Kind
  certifiedCharacterAtDeath : Evidence := .unknown
  deriving Repr

def Position.bound (p : Position) : Guard := .all [
  p.claimant.estate.death,
  p.valuation.bound p.claimant p.valuation.currency,
  .check "Das konkrete Recht oder die konkrete Verbindlichkeit ist mit ihrem Rechtsgrund bezeichnet" !p.legalBasis.isEmpty,
  fact pendingSource "Die rechtliche Einordnung der Bedingung oder Ungewissheit betrifft den Stand beim Erbfall"
    p.certifiedCharacterAtDeath,
  (match p.kind with
   | .uncertainRight | .insecureRight => .check "Die Ungewissheit oder Unsicherheit betrifft ein Recht des Nachlasses" (p.direction == .right)
   | .doubtfulLiability => .check "Die zweifelhafte Position ist eine Verbindlichkeit des Nachlasses" (p.direction == .liability)
   | .unknown => gap pendingSource "Bedingung oder einer gleichgestellte Ungewissheit der konkreten Position ist ermittelt"
   | .disputed => fact pendingSource "Rechtliche Einordnung der maßgeblichen Position ist streitig" .disputed
   | _ => .top)]

def Position.includesResolutive (p : Position) : Guard :=
  .all [p.bound,.check "Die konkret zugeordnete Bedingung wirkt bei Eintritt auflösend" (p.kind == .resolutive)]

def Position.initial (p : Position) : Option Nat :=
  if !(p.bound).established then none
  else if p.kind.omits then some 0
  else if p.kind == .resolutive && p.valuation.methodAccepted.established then some p.valuation.amount
  else none

def Position.forAssessment (p : Position) : Option ValuedPosition :=
  p.initial.map (fun n => if p.kind.omits then {p.valuation with amount := n,method := .appraised .yes} else p.valuation)

inductive Resolution where
  | conditionOccurs (confirmedLegalOccurrence : Evidence)
  | positionEstablished (confirmedLegalEstablishmentOrCollection : Evidence)
  | positionExcluded (confirmedEffectOfTheClarification : Evidence)
  | unknown | disputed
  deriving Repr

structure Change where
  claim : ClaimKey
  position : String
  legalBasis : String
  occurrence : Occurrence
  result : Resolution
  deriving Repr

def Change.conflictsWithInitial (e : Change) (p : Position) : Bool :=
  e.claim == p.claimant.key && e.position == p.valuation.position && e.legalBasis == p.legalBasis &&
  !e.occurrence.name.isEmpty && e.occurrence.established == .yes && p.certifiedCharacterAtDeath == .yes &&
  e.occurrence.atTime < p.claimant.estate.fallAt &&
  (match e.result with
   | .conditionOccurs .yes => p.kind == .suspensive || p.kind == .resolutive
   | .positionEstablished .yes | .positionExcluded .yes => p.kind.doubtful
   | _ => false)

def Change.bound (e : Change) (p : Position) : Guard := .all [
  p.bound,
  .check "Die veränderte Rechtslage betrifft genau dieselbe bedingte oder ungewisse Position"
    (e.claim == p.claimant.key && e.position == p.valuation.position && e.legalBasis == p.legalBasis &&
      !e.occurrence.name.isEmpty),
  e.occurrence.observed p.claimant.estate.asOf "Eintritt der Bedingung oder Klärung der fraglichen Position" [adjustmentSource],
  if e.conflictsWithInitial p then
    fact adjustmentSource "Belegter früher Eintritt widerspricht der zugleich bestätigten bedingten oder ungeklärten Position beim Erbfall" .disputed
  else if e.occurrence.atTime == p.claimant.estate.fallAt then
    gap adjustmentSource "Reihenfolge von Erbfall und Eintritt oder Klärung bei derselben Zeitmarke ist bekannt"
  else .check "Eintritt oder Klärung folgt auf den konkreten Erbfall" (p.claimant.estate.fallAt < e.occurrence.atTime),
  match e.result with
  | .conditionOccurs proof => .all [
      .check "Der aufgelöste Vorgang ist eine rechtliche Bedingung dieser Position" (p.kind == .suspensive || p.kind == .resolutive),
      fact adjustmentSource "Eintritt der genau bezeichneten Bedingung ist rechtlich festgestellt" proof]
  | .positionEstablished proof | .positionExcluded proof => .all [
      .check "Die geklärte Position ist ein ungewisses oder unsicheres Recht oder eine zweifelhafte Verbindlichkeit" p.kind.doubtful,
      fact doubtfulSource "Die Klärung ist für genau diese Rechtsposition rechtlich wirksam beurteilt" proof]
  | .unknown => gap adjustmentSource "Die genaue rechtliche Wirkung des konkret bezeichneten Vorgangs ist geprüft"
  | .disputed => fact adjustmentSource "Eintritt, Klärung oder Rechtswirkung der Position ist streitig" .disputed]

def Change.current (e : Change) (p : Position) : Option Nat := do
  if !(e.bound p).established then none else
    match e.result with
    | .conditionOccurs _ =>
      if p.kind == .resolutive then some 0
      else if p.valuation.methodAccepted.established then some p.valuation.amount else none
    | .positionExcluded _ => some 0
    | .positionEstablished _ =>
      if p.valuation.methodAccepted.established then some p.valuation.amount else none
    | _ => none

def Change.delta (e : Change) (p : Position) : Option Int := do
  let old ← p.initial
  let newValue ← e.current p
  pure (p.direction.signed newValue - p.direction.signed old)

def Change.entryOf (e : Change) (p : Position) (inventory : EstateInventory) : Option ValuedPosition :=
  if e.claim != inventory.claimant.key || e.position != p.valuation.position then none
  else match p.direction with
    | .right => (inventory.assets.find? (fun a => a.measured.position == e.position &&
        (a.excludesAdvanceFor inventory.claimant).established false)).map (·.measured)
    | .liability => inventory.liabilities.find? (·.position == e.position)

def Change.effectOnCompulsoryValue (e : Change) (p : Position) (inventory : EstateInventory) (q : QuotaBasis) : Option Rat := do
  let delta ← e.delta p
  let settlement ← inventory.netAtDeath
  let bookEntry ← e.entryOf p inventory
  let oldAmount ← p.initial
  if inventory.currency != p.valuation.currency || bookEntry.currency != p.valuation.currency ||
      bookEntry.amount != oldAmount || !(q.supported p.claimant).established then none else
    let quote ← q.statutoryQuota p.claimant
    let oldPositive := Int.ofNat settlement.toNat
    let newPositive := Int.ofNat (settlement + delta).toNat
    pure (mkRat (newPositive - oldPositive) 2 * quote)

structure AdministrationReview where
  claim : ClaimKey
  position : String
  heir : LiableHeir
  claimantIsCreditorOfThisCompulsoryShare : Evidence := .unknown
  theConcreteStepCorrespondsToProperAdministration : Evidence := .unknown
  deriving Repr

def AdministrationReview.bound (d : AdministrationReview) (p : Position) (kind : Kind) (source : String) : Guard := .all [
  p.bound,p.claimant.eligible,d.heir.isOtherHeir p.claimant source,
  .check "Verwaltungsprüfung betrifft genau die bezeichnete Rechtsposition und ihren Pflichtteilsberechtigten"
    (d.claim == p.claimant.key && d.position == p.valuation.position && p.kind == kind),
  fact source "Die bezeichnete Person ist gegenüber diesem Erben Gläubiger des konkret untersuchten Pflichtteils"
    d.claimantIsCreditorOfThisCompulsoryShare,
  fact source "Die Maßnahme entspricht im konkret untersuchten Umfang ordnungsmäßiger Verwaltung"
    d.theConcreteStepCorrespondsToProperAdministration]

def Position.findings (p : Position) (later : Option Change) (d : Option AdministrationReview)
    (inventory : Option EstateInventory := none) (q : QuotaBasis := .unknown) : List (Branch String) :=
  let subject := p.claimant.subject ++ " · " ++ p.valuation.position
  let t := some p.claimant.estate.fallAt
  let value := later.bind (fun e => inventory.bind (e.effectOnCompulsoryValue p · q))
  let initialConsistency := if later.any (·.conflictsWithInitial p) then
      fact adjustmentSource "Der konkret dokumentierte frühere Eintritt widerspricht der eigenen Einstufung für den Erbfall" .disputed
    else .top
  [emit "2313-suspensively-conditioned-position-is-not-counted-in-the-initial-valuation" subject
    "Die aufschiebend bedingte Position bleibt für den zunächst zum Erbfall angesetzten Nachlasswert außer Ansatz."
    pendingSource (.all [p.bound,initialConsistency,.check "Die Bedingung wirkt bei Eintritt aufschiebend" (p.kind == .suspensive)]) t,
   emit "2313-resolutively-conditioned-position-is-included-as-if-unconditional" subject
    "Die auflösend bedingte Position geht zunächst wie eine unbedingte Position in die Bewertung ein."
    resolvingSource (.all [p.includesResolutive,initialConsistency]) t,
   emit "2313-the-law-requires-adjustment-for-this-verified-change" subject
    (value.elim "Die veränderte Rechtslage erfordert eine entsprechende Ausgleichung."
      (fun n => s!"Die Wertänderung des Pflichtteils in dieser Rechnung beträgt {n} kleinere Währungseinheiten ({p.valuation.currency})."))
    adjustmentSource (later.elim (gap adjustmentSource "Eintritt oder Klärung für die genau bezeichnete Position ist festgestellt") (·.bound p))
    (later.map (·.occurrence.atTime)),
   emit "2313-uncertain-insecure-or-doubtful-position-is-treated-like-one-suspensively-conditioned" subject
    "Die geprüfte ungewisse, unsichere oder zweifelhafte Position wird wie eine aufschiebend bedingte Position behandelt."
    doubtfulSource (.all [p.bound,initialConsistency,.check "Die Position gehört zu einem Zweig des Absatzes 2" p.kind.doubtful]) t,
   emit "2313-heir-owes-establishment-of-the-uncertain-estate-right" subject
    "Der konkret bezeichnete Erbe muss für die Feststellung des ungewissen Nachlassrechts sorgen, soweit die Maßnahme ordnungsmäßiger Verwaltung entspricht."
    establishSource (d.elim (gap establishSource "Pflichtteilsverhältnis und konkrete ordnungsmäßige Feststellungsmaßnahme sind geprüft")
      (·.bound p .uncertainRight establishSource)),
   emit "2313-heir-owes-pursuit-of-the-insecure-estate-right" subject
    "Der konkret bezeichnete Erbe muss das unsichere Nachlassrecht im Umfang ordnungsmäßiger Verwaltung verfolgen."
    pursueSource (d.elim (gap pursueSource "Pflichtteilsverhältnis und konkrete ordnungsmäßige Verfolgungsmaßnahme sind geprüft")
      (·.bound p .insecureRight pursueSource))] ++
  (if p.kind == .resolutive then
    [emit "2313-amount-of-the-initially-included-position-is-established" subject
      (p.initial.elim "Der Geldansatz der rechtlich einzubeziehenden Position ist fachlich ermittelt."
        (fun n => s!"Der anfängliche Geldansatz beträgt {n} kleinere Währungseinheiten ({p.valuation.currency})."))
      resolvingSource (.all [p.includesResolutive,initialConsistency,p.valuation.methodAccepted]) t]
   else [])

namespace Examples

open CompulsoryShareBasics.Examples (anna probate heir q)

private def val : ValuedPosition := ⟨anna.key.estate,"Konkrete Rechtspflicht zu Bestand R4",probate.fallAt,"EUR",400000,.yes,.appraised .yes⟩
private def pending : Position := ⟨anna,val,.right,"Bedingungsvereinbarung V18",.suspensive,.yes⟩
private def resolutive : Position := {pending with direction := .liability,kind := .resolutive}
private def uncertain : Position := {pending with kind := .uncertainRight}
private def insecure : Position := {pending with kind := .insecureRight}
private def doubtful : Position := {pending with direction := .liability,kind := .doubtfulLiability}
private def occurs : Change := ⟨anna.key,val.position,pending.legalBasis,⟨"Bedingungseintritt E7",260,.yes⟩,.conditionOccurs .yes⟩
private def settledDebt : Change := {occurs with result := .positionEstablished .yes}
private def administration : AdministrationReview := ⟨anna.key,val.position,heir,.yes,.yes⟩
private def baseAsset : ValuedPosition := {
  val with
  position := "Rechtsbeständiges Kontoguthaben G3"
  amount := 12000000 }
private def normalized : ValuedPosition := {val with amount := 0}
private def inventory : EstateInventory := ⟨anna,"EUR",[⟨baseAsset,.otherwiseEstablished .no⟩,
  ⟨normalized,.otherwiseEstablished .no⟩],[],.yes⟩
private def alreadyIncluded : EstateInventory := {
  inventory with
  assets := [⟨baseAsset,.otherwiseEstablished .no⟩,⟨val,.otherwiseEstablished .no⟩] }
private def wasAdvance : EstateInventory := {
  inventory with
  assets := [⟨baseAsset,.otherwiseEstablished .no⟩,⟨normalized,.otherwiseEstablished .yes⟩] }
private def differentCurrency : EstateInventory := {
  inventory with
  currency := "CHF"
  assets := [⟨{baseAsset with currency := "CHF"},.otherwiseEstablished .no⟩,
    ⟨{normalized with currency := "CHF"},.otherwiseEstablished .no⟩] }
private def wrongPhase : Change := {occurs with occurrence.atTime := 120}
private def earlierNegative : Change := {wrongPhase with result := .conditionOccurs .no}
private def resolutiveWithoutValue : Position := {resolutive with valuation.method := .unknown}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 43000000
set_option maxRecDepth 19000

theorem positive_and_negative_amounts_change_only_on_an_exactly_linked_later_event :
    pending.initial = some 0 && resolutive.initial = some 400000 &&
    (occurs.delta pending) = some 400000 && (occurs.delta resolutive) = some 400000 &&
    uncertain.initial = some 0 && insecure.initial = some 0 && doubtful.initial = some 0 &&
    (settledDebt.delta doubtful) = some (-400000) &&
    disputed (wrongPhase.bound pending) &&
    !earlierNegative.conflictsWithInitial pending &&
    resolutiveWithoutValue.includesResolutive.established && resolutiveWithoutValue.initial = none &&
    ({occurs with position := "Ein nicht zugeordnetes Recht"}.delta pending) = none := by decide

theorem only_a_correctly_assessed_estate_position_changes_the_exact_compulsory_share_value :
    (occurs.effectOnCompulsoryValue pending inventory q) = some 100000 &&
    (occurs.effectOnCompulsoryValue pending alreadyIncluded q) = none &&
    (occurs.effectOnCompulsoryValue pending wasAdvance q) = none &&
    (occurs.effectOnCompulsoryValue pending differentCurrency q) = none &&
    openGuard ({occurs with occurrence.established := .unknown}.bound pending) := by decide

theorem uncertain_and_insecure_rights_have_distinct_duties_within_proper_administration :
    (administration.bound uncertain .uncertainRight establishSource).established &&
    (administration.bound insecure .insecureRight pursueSource).established &&
    (administration.bound insecure .uncertainRight establishSource).established false &&
    (administration.bound doubtful .insecureRight pursueSource).established false &&
    ({administration with theConcreteStepCorrespondsToProperAdministration := .no}.bound
      insecure .insecureRight pursueSource).established false := by decide

private def row (id description : String) (results : List (Branch String)) : PackageCase :=
  ⟨"CPCV-" ++ id,description,results,some probate.asOf,[],
    ["Die einzelnen Positionen und späteren Änderungen sind gegenstands- und zeitbezogen festgestellt."]⟩

def cases : List PackageCase := [
  row "SUSPENSIVE-RIGHT-LATER-OCCURS" "Das Recht ist beim Erbfall aufschiebend bedingt. Der spätere Eintritt erhöht den in dieser Fallakte berechneten Pflichtteilswert."
    (pending.findings (some occurs) none (some inventory) q),
  row "RESOLUTIVE-LIABILITY-LATER-DROPS" "Die auflösend bedingte Verbindlichkeit wird zunächst angesetzt. Durch den späteren Bedingungseintritt fällt sie weg."
    (resolutive.findings (some occurs) none),
  row "RESOLUTIVE-LIABILITY-WITH-OPEN-VALUE" "Die Schuld ist nachweislich auflösend bedingt. Ihr fachlich ermittelter Betrag zum Erbfall steht noch aus."
    (resolutiveWithoutValue.findings none none),
  row "UNCERTAIN-RIGHT-PENDING-ESTABLISHMENT" "Das ungewisse Nachlassrecht bleibt beim Wertansatz vorläufig außer Ansatz, der Erbe muss für dessen Feststellung sorgen."
    (uncertain.findings none (some administration)),
  row "INSECURE-RIGHT-NOT-PROPER-TO-PURSUE" "Eine Verfolgung des unsicheren Rechts entspricht im konkreten Umfang nachweislich keiner ordnungsmäßigen Verwaltung."
    (insecure.findings none (some {administration with theConcreteStepCorrespondsToProperAdministration := .no})),
  row "INSECURE-RIGHT-OWED-TO-PURSUE" "Die konkret erforderliche Verfolgung des unsicheren Nachlassrechts entspricht ordnungsmäßiger Verwaltung."
    (insecure.findings none (some administration)),
  row "DOUBTFUL-DEBT-BECOMES-ESTABLISHED" "Die beim Erbfall zweifelhafte Verbindlichkeit wird später rechtlich bestätigt und geht dann als Abzug ein."
    (doubtful.findings (some settledDebt) none),
  row "CONDITION-ALREADY-OCCURRED-BEFORE-DEATH" "Der zugeordnete Bedingungseintritt vor dem Erbfall widerspricht dem Beleg einer beim Erbfall noch aufschiebend bedingten Rechtsposition."
    (pending.findings (some wrongPhase) none)]

end Examples

def package : Package := ⟨"compulsory-share-conditional-valuation",
  "Bedingte, ungewisse oder unsichere Nachlasspositionen für den Pflichtteil nach § 2313 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareConditionalValuation
