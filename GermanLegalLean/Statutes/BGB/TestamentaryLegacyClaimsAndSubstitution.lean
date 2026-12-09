import GermanLegalLean.Statutes.BGB.TestamentaryLegacyProcurement

namespace GermanLegalLean.BGB.TestamentaryLegacyClaimsAndSubstitution

open InheritanceAcceptance (Observed)
open TestamentaryLegacyAllocation (Legacy ScopeKey)
open TestamentaryLegacyAllocation.Burden (RoleAt)
open TestamentaryLegacyObjectExtent (Interpretation)
open MortgageEstablishmentAndScope (Money)

abbrev objectSource := "bgb.2173.1.delivered-object-in-estate-included-in-doubt"
abbrev moneySource := "bgb.2173.2.corresponding-money-included-in-doubt-without-estate-cash-requirement"
abbrev claimSource := "bgb.2175.1.claim-against-heir-deemed-to-survive-merger-for-legacy"
abbrev encumbranceSource := "bgb.2175.1.right-over-heirs-thing-or-right-deemed-to-survive-merger-for-legacy"

private def premise (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  .fact label evidence refs

private def missing (label : String) (refs : List String) : Guard := premise label .unknown refs
private def disputed (label : String) (refs : List String) : Guard := premise label .disputed refs

private def report (id subject outcome : String) (source : String) (g : Guard)
    (time : Option Tick := none) : Branch String :=
  ⟨id, [source], subject, outcome, g, if g.established then time else none⟩

namespace PaymentSubstitute

inductive Content where
  | nonMonetary (description : String)
  | monetary (nominal : Money)
  | unknown | disputed
  deriving BEq, Repr

structure ClaimKey where
  scope : ScopeKey
  debtor : String
  content : Content
  deriving BEq, Repr

structure Claim where
  legacy : Legacy
  debtor : String
  content : Content
  testatorsClaimInBequeathedExtent : Evidence := .unknown
  deriving Repr

def Claim.key (c : Claim) : ClaimKey := ⟨c.legacy.scope.key, c.debtor, c.content⟩

def Claim.guard (c : Claim) (refs : List String) : Guard := .all [c.legacy.guard refs,
  .check "Schuldner der genau bezeichneten vermachten Forderung ist bestimmt"
    (!c.debtor.isEmpty && c.debtor != c.key.scope.testator),
  premise "Die vermachte Forderung stand dem Erblasser in genau diesem geprüften Umfang zu"
    c.testatorsClaimInBequeathedExtent refs]

inductive Delivered where
  | object (id : String)
  | sum (value : Money)
  | unknown | disputed
  deriving BEq, Repr

structure Performance where
  key : ClaimKey
  operation : String
  performer : String
  recipient : String
  occurred : Observed := {}
  delivered : Delivered := .unknown
  dischargesExactlyBequeathedExtent : Evidence := .unknown
  deriving Repr

private def Performance.matches (p : Performance) (c : Claim) : Bool :=
  p.key == c.key && !p.operation.isEmpty && !p.performer.isEmpty && !p.recipient.isEmpty

def Performance.beforeOpening (p : Performance) (c : Claim) (refs : List String) : Guard :=
  if !p.matches c then
    missing "Eine konkrete Leistung mit Leistendem und Empfänger ist dieser Forderung zugeordnet" refs
  else .all [premise "Die beobachtete Leistung bewirkt die Erfüllung gerade des vermachten Umfangs"
      p.dischargesExactlyBequeathedExtent refs,
    match p.occurred.occurred, p.occurred.time with
    | .yes, some atTime => if atTime == c.key.scope.fall then
        missing "Zeitliche Reihenfolge von Leistung und Erbfall bei derselben Zeitmarke" refs
      else .check s!"Die Leistung ist bei t={atTime} vor dem Erbfall bewirkt" (atTime < c.key.scope.fall)
    | .no, _ => premise "Die Erfüllungsleistung ist erfolgt" .no refs
    | .disputed, _ => disputed "Eintritt der Leistung ist streitig" refs
    | _, _ => missing "Tatsächliche Leistung auf die Forderung und Zeitpunkt der Leistung sind belegt" refs]

structure EstateItem where
  key : ClaimKey
  operation : String
  object : String
  checkedAt : Tick
  stillInEstate : Evidence := .unknown
  deriving Repr

def EstateItem.contains (e : EstateItem) (c : Claim) (p : Performance) (object : String) (refs : List String) : Guard :=
  if e.key != c.key || e.operation != p.operation || e.object != object || e.checkedAt != c.key.scope.fall then
    missing "Bestand beim Erbfall betrifft genau den geleisteten Gegenstand" refs
  else premise "Genau der geleistete Gegenstand ist beim Erbfall noch in der Erbschaft vorhanden"
    e.stillInEstate refs

structure DirectionReview where
  key : ClaimKey
  operation : String
  candidate : Delivered
  checkedAt : Tick
  legallyChecked : Evidence := .unknown
  result : Interpretation := .unknown
  deriving Repr

def DirectionReview.includes (r : DirectionReview) (c : Claim) (p : Performance) (d : Delivered)
    (refs : List String) : Guard :=
  if r.key != c.key || r.operation != p.operation || r.checkedAt != c.legacy.scope.asOf || r.candidate != d then
    missing "Auslegung betrifft diese Klausel, denselben Leistungsfall und die konkret vorgesehene Ersatzposition" refs
  else if r.legallyChecked != .yes then
    if r.legallyChecked == .disputed then disputed "Auslegung für diese Ersatzposition ist streitig" refs
    else missing "Auslegung für diese Ersatzposition ist rechtlich geprüft" refs
  else match r.result with
    | .statutoryDoubt => premise "Nach Einzelfallauslegung bleibt der von der Zweifelsregel erfasste Zweifel" .yes refs
    | .sameOutcome => premise "Der ermittelte Wille erfasst diese Ersatzposition" .yes refs
    | .differentOutcome => premise "Der ermittelte Wille schließt diese Ersatzposition aus" .no refs
    | .unknown => missing "Wille zum Übergang auf die Ersatzposition ist ermittelt" refs
    | .disputed => disputed "Wille für diese Ersatzposition ist streitig" refs

structure Facts where
  claim : Claim
  payment : Option Performance := none
  contents : Option EstateItem := none
  direction : Option DirectionReview := none
  deriving Repr

private def Facts.directionGuard (f : Facts) (p : Performance) (d : Delivered) (refs : List String) : Guard :=
  match f.direction with
  | some review => review.includes f.claim p d refs
  | none => missing "Auslegung der Zuwendung für den Erfüllungsfall" refs

private def Facts.withPerformance (f : Facts) (refs : List String) (review : Performance → Guard) : Guard :=
  match f.payment with
  | some p =>
    if p.matches f.claim then .all [p.beforeOpening f.claim refs, review p]
    else missing "Leistungsakte ist genau dieser vermachten Forderung zugeordnet" refs
  | none => missing "Tatsächliche Leistung auf die vermachte Forderung vor dem Erbfall" refs

def Facts.objectIncluded (f : Facts) : Guard :=
  let refs := [objectSource]
  .all [f.claim.guard refs,
    match f.claim.content with
    | .monetary _ => premise "Für eine Geldforderung wird die Summenvariante geprüft" .no refs
    | .nonMonetary description => .all [.check "Der nicht auf Geld gerichtete Leistungsinhalt ist bestimmt" !description.isEmpty,
      (f.withPerformance refs fun p =>
        match p.delivered with
        | .object object => .all [.check "Der tatsächlich geleistete Gegenstand ist identifiziert" !object.isEmpty,
            (match f.contents with
            | some e => e.contains f.claim p object refs
            | none => missing "Verbleib genau des geleisteten Gegenstands beim Erbfall" refs),
            f.directionGuard p (.object object) refs]
        | .sum _ => missing "Einordnung einer Geldleistung an Stelle des nicht auf Geld gerichteten Gegenstands" refs
        | .unknown => missing "Tatsächlich geleisteter Gegenstand ist ermittelt" refs
        | .disputed => disputed "Tatsächlich geleisteter Gegenstand ist streitig" refs)]
    | .unknown => missing "Leistungsinhalt der vermachten Forderung" refs
    | .disputed => disputed "Leistungsinhalt der vermachten Forderung ist streitig" refs]

def Facts.moneyIncluded (f : Facts) : Guard :=
  let refs := [moneySource]
  .all [f.claim.guard refs,
    match f.claim.content with
    | .nonMonetary _ => premise "Die vermachte Forderung war auf Zahlung einer Geldsumme gerichtet" .no refs
    | .monetary expected => .all [.check "Währung und nominale Höhe des geprüften Forderungsumfangs sind bestimmt"
        expected.positive,
      (f.withPerformance refs fun p =>
          match p.delivered with
          | .sum actual =>
            if expected == actual then f.directionGuard p (.sum expected) refs
            else missing "Geleisteter Betrag ist dem genauen vermachten Geldumfang zugeordnet" refs
          | .object _ => missing "Rechtswirkung der Sachleistung auf die bezeichnete Geldforderung" refs
          | .unknown => missing "Die der vermachten Forderung entsprechende Geldsumme wurde tatsächlich geleistet" refs
          | .disputed => disputed "Geleistete Geldsumme ist streitig" refs)]
    | .unknown => missing "Leistungsinhalt der vermachten Forderung" refs
    | .disputed => disputed "Leistungsinhalt der vermachten Forderung ist streitig" refs]

def Facts.objectReplacement? (f : Facts) : Option String := do
  if !f.objectIncluded.established then none else
    match (← f.payment).delivered with
    | .object object => some object
    | _ => none

def Facts.moneyReplacement? (f : Facts) : Option Money :=
  if !f.moneyIncluded.established then none else
    match f.claim.content with
    | .monetary n => some n
    | _ => none

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.claim.legacy.scope.subject
  let opening := some f.claim.key.scope.fall
  let money := f.moneyReplacement?.map (fun n => s!"{n.units} {n.currencyUnit}") |>.getD "offen"
  [report "2173-delivered-object-replaces-claim-for-legacy" subject
     s!"Der beim Erbfall noch in der Erbschaft vorhandene Leistungsgegenstand {f.objectReplacement?.getD "offen"} gilt im untersuchten Ausschnitt als zugewendet."
     objectSource f.objectIncluded opening,
   report "2173-equivalent-money-replaces-paid-claim-for-legacy" subject
     s!"Die entsprechende Geldsumme von {money} gilt im untersuchten Ausschnitt als vermacht. Ihr Bestand in der Erbschaft ist hierfür unerheblich."
     moneySource f.moneyIncluded opening]

end PaymentSubstitute

namespace Merger

inductive Asset where
  | thing (id : String) | right (id : String)
  deriving BEq, Repr

private def Asset.id : Asset → String
  | .thing id | .right id => id

inductive Relation where
  | personalClaim (priorDebtor : String) (owedToTestatorBeforeOpening : Evidence)
  | rightOnHeirAsset (asset : Asset) (priorOwner : String) (assetsBurdenedBeforeOpening : Evidence)
  | unknown | disputed
  deriving Repr

inductive Basis where
  | rightAndLiability | rightAndBurden
  deriving BEq, Repr

structure MergerKey where
  scope : ScopeKey
  heir : String
  deriving BEq, Repr

inductive Cause where
  | legalUnion (basis : Basis) (thisRelationExtinguishedByThisUnion : Evidence)
  | unaffected (competentReview : Evidence)
  | otherExtinction (differentCauseReviewed : Evidence)
  | unknown | disputed
  deriving Repr

structure ExtinctionReview where
  key : MergerKey
  estateEvent : String
  legalEffectAt : Tick
  cause : Cause
  deriving Repr

def ExtinctionReview.throughDeath (r : ExtinctionReview) (k : MergerKey) (basis : Basis)
    (refs : List String) : Guard :=
  if r.key != k || r.estateEvent.isEmpty || r.legalEffectAt != k.scope.fall then
    missing "Rechtswirkung ist dem bezeichneten Erben, Erbfall und vermachten Rechtsverhältnis zugeordnet" refs
  else match r.cause with
    | .legalUnion actual extinguished =>
      if actual != basis then disputed "Akte enthält eine andere Art der Vereinigung als das bezeichnete Rechtsverhältnis" refs
      else premise "Das konkrete Rechtsverhältnis ist infolge dieses Erbfalls durch die bezeichnete Vereinigung erloschen"
        extinguished refs
    | .unaffected e | .otherExtinction e =>
      if e == .yes then premise "Das Rechtsverhältnis ist durch Vereinigung bei diesem Erbfall erloschen" .no refs
      else if e == .disputed then disputed "Ausschluss der erbfallbedingten Vereinigung ist streitig" refs
      else missing "Auf diesen Erbfall bezogene Ursache des Erlöschens ist geprüft" refs
    | .unknown => missing "Rechtlich erhebliche Vereinigung und ursächliches Erlöschen sind geprüft" refs
    | .disputed => disputed "Vereinigung oder hiervon verursachtes Erlöschen ist streitig" refs

structure Facts where
  legacy : Legacy
  heir : String
  relation : Relation
  roleAtOpening : Option RoleAt := none
  merger : Option ExtinctionReview := none
  deriving Repr

def Facts.key (f : Facts) : MergerKey := ⟨f.legacy.scope.key, f.heir⟩

private def Facts.scope (f : Facts) (refs : List String) : Guard := .all [f.legacy.guard refs,
  .check "Der Erbe ist vom bezeichneten Erblasser unterschieden" (!f.heir.isEmpty && f.heir != f.key.scope.testator),
  match f.roleAtOpening with
  | some role => role.isRole f.legacy.scope f.heir f.key.scope.fall .heir refs
  | none => missing "Stellung der bezeichneten Person als Erbe bei diesem Erbfall" refs]

private def Facts.extinction (f : Facts) (basis : Basis) (refs : List String) : Guard :=
  match f.merger with
  | some r => r.throughDeath f.key basis refs
  | none => missing "Konkretes Erlöschen durch Vereinigung infolge dieses Erbfalls ist geprüft" refs

def Facts.claimRetained (f : Facts) : Guard :=
  let refs := [claimSource]
  .all [f.scope refs,
    match f.relation with
    | .personalClaim debtor owed => .all [.check "Gerade der Erbe ist Schuldner der vermachten Forderung" (debtor == f.heir),
        premise "Dem Erblasser stand diese vermachte Forderung vor dem Erbfall gegen den Erben zu" owed refs,
        f.extinction .rightAndLiability refs]
    | .rightOnHeirAsset _ _ _ => .bottom
    | .unknown => missing "Vermachte Forderung des Erblassers gegen den Erben ist festgestellt" refs
    | .disputed => disputed "Art des vermachten Rechtsverhältnisses ist streitig" refs]

def Facts.encumbranceRetained (f : Facts) : Guard :=
  let refs := [encumbranceSource]
  .all [f.scope refs,
    match f.relation with
    | .rightOnHeirAsset asset owner burdened => .all [
        .check "Die bezeichnete belastete Sache oder das bezeichnete belastete Recht gehört gerade dem Erben"
          (!asset.id.isEmpty && owner == f.heir),
        premise "Das vermachte Recht des Erblassers belastete genau diese Sache oder dieses Recht des Erben"
          burdened refs,
        f.extinction .rightAndBurden refs]
    | .personalClaim _ _ => .bottom
    | .unknown => missing "Vermachtes Recht an bestimmter Sache oder bestimmtem Recht des Erben ist festgestellt" refs
    | .disputed => disputed "Art des vermachten Rechtsverhältnisses ist streitig" refs]

def Facts.retainedForLegacy (f : Facts) : Guard := .any [f.claimRetained, f.encumbranceRetained]

def Facts.rules (f : Facts) : List (Branch String) :=
  let subject := f.legacy.scope.subject
  let opening := some f.key.scope.fall
  [report "2175-claim-against-heir-deemed-retained-for-legacy" subject
     "Die Forderung des Erblassers gegen den Erben gilt für dieses Vermächtnis als fortbestehend."
     claimSource f.claimRetained opening,
   report "2175-encumbrance-over-heirs-asset-deemed-retained-for-legacy" subject
     "Das Recht an der Sache oder am Recht des Erben gilt für dieses Vermächtnis als fortbestehend."
     encumbranceSource f.encumbranceRetained opening]

end Merger

namespace Examples

open TestamentaryDesignations (Evaluation Gift Will)

private def heir := "Idris"
private def testator := "Ella"
private def deliveredObject := "Drehbank D6"

def legacy (id benefit : String) (asOf : Tick := 52) : Legacy :=
  let review : Evaluation := ⟨id, "", asOf, .yes⟩
  let will : Will := ⟨review, "Testament E9", testator, Observed.at 4⟩
  let willGift : Gift := ⟨will, "Klausel A3", "Nachlass Ella", 30, .yes, .yes, .unknown, .unknown⟩
  ⟨⟨willGift, benefit, "im bezeichneten Umfang", .yes⟩, .yes⟩

private def value : Money := ⟨38500, "Cent"⟩

private def fromClaim (id : String) (monetary := false) : PaymentSubstitute.Facts :=
  let c : PaymentSubstitute.Claim := ⟨legacy id "Forderung F3", "Valeska",
    if monetary then .monetary value else .nonMonetary "Herausgabe der Drehbank", .yes⟩
  let delivered : PaymentSubstitute.Delivered := if monetary then .sum value else .object deliveredObject
  let p : PaymentSubstitute.Performance := ⟨c.key, "Erfüllung A6", "Valeska", testator, Observed.at 18, delivered, .yes⟩
  ⟨c, some p, some ⟨c.key, p.operation, deliveredObject, 30, .yes⟩,
    some ⟨c.key, p.operation, delivered, 52, .yes, .statutoryDoubt⟩⟩

private def adjustPayment (f : PaymentSubstitute.Facts) (observed : Observed) : PaymentSubstitute.Facts :=
  { f with payment := f.payment.map fun (p : PaymentSubstitute.Performance) => { p with occurred := observed } }

private def adjustEstate (f : PaymentSubstitute.Facts) (e : Evidence) : PaymentSubstitute.Facts :=
  { f with contents := f.contents.map fun (r : PaymentSubstitute.EstateItem) => { r with stillInEstate := e } }

private def merger (id : String) (relation : Merger.Relation) (basis : Merger.Basis) : Merger.Facts :=
  let f : Merger.Facts := ⟨legacy id "Recht E8", heir, relation, none, none⟩
  { f with
    roleAtOpening := some ⟨f.key.scope, heir, .heir, 30, .yes⟩
    merger := some ⟨f.key, "Erbfall Ella", 30, .legalUnion basis .yes⟩ }

private def mergedClaim (id : String) (debtor : String := heir) : Merger.Facts :=
  merger id (.personalClaim debtor .yes) .rightAndLiability

private def mergedCharge (id : String) (asset : Merger.Asset) : Merger.Facts :=
  merger id (.rightOnHeirAsset asset heir .yes) .rightAndBurden

private def openGuard (g : Guard) : Prop := g.established = false ∧ g.established false = false
private instance (g : Guard) : Decidable (openGuard g) :=
  inferInstanceAs (Decidable (g.established = false ∧ g.established false = false))

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem the_object_must_be_the_very_one_delivered_before_opening_and_retained :
    let direct := fromClaim "1"
    let unrelated := { direct with contents := direct.contents.map fun (r : PaymentSubstitute.EstateItem) =>
      { r with object := "Fremde Drehbank F2" } }
    direct.objectReplacement? = some deliveredObject ∧
    (adjustEstate direct .no).objectIncluded.established false = true ∧
    openGuard unrelated.objectIncluded ∧
    (adjustPayment direct (Observed.at 34)).objectIncluded.established false = true ∧
    openGuard (adjustPayment direct (Observed.at 30)).objectIncluded := by decide

theorem money_replaces_a_paid_monetary_claim_without_cash_in_the_estate :
    let direct := fromClaim "2" true
    let noCashProof := { direct with contents := none }
    let notPaid := adjustPayment direct .absent
    let wrongAmount := { direct with payment := direct.payment.map fun (p : PaymentSubstitute.Performance) =>
      { p with delivered := .sum ⟨38000, "Cent"⟩ } }
    direct.moneyReplacement?.isSome = true ∧ noCashProof.moneyReplacement?.isSome = true ∧
    direct.objectIncluded.established false = true ∧
    notPaid.moneyIncluded.established false = true ∧ openGuard wrongAmount.moneyIncluded := by decide

theorem contrary_intent_blocks_the_presumption_for_the_same_substitute :
    let direct := fromClaim "3" true
    let alternative := { direct with direction := direct.direction.map fun (r : PaymentSubstitute.DirectionReview) =>
      { r with result := .differentOutcome } }
    let elsewhere := { alternative with direction := alternative.direction.map fun (r : PaymentSubstitute.DirectionReview) =>
      { r with operation := "Anderer Vorgang" } }
    direct.moneyIncluded.established = true ∧ alternative.moneyIncluded.established false = true ∧
    openGuard elsewhere.moneyIncluded := by decide

theorem merger_must_be_caused_by_this_death_in_the_heirs_own_legal_relation :
    let direct := mergedClaim "4"
    let differentCause := { direct with merger := some ⟨direct.key, "Erbfall Ella", 30, .otherExtinction .yes⟩ }
    let later := { direct with merger := some ⟨direct.key, "Erbfall Ella", 34, .legalUnion .rightAndLiability .yes⟩ }
    direct.retainedForLegacy.established = true ∧
    (mergedClaim "5" "Amir").retainedForLegacy.established false = true ∧
    differentCause.retainedForLegacy.established false = true ∧ openGuard later.retainedForLegacy := by decide

theorem merger_of_a_right_can_qualify_for_a_thing_or_a_right_of_the_heir :
    let thing := mergedCharge "6" (.thing "Flur 18, Blatt 37")
    let right := mergedCharge "7" (.right "Vererbliches Erbbaurecht A2")
    let confused := { right with merger := some ⟨right.key, "Erbfall Ella", 30, .legalUnion .rightAndLiability .yes⟩ }
    thing.encumbranceRetained.established = true ∧ right.encumbranceRetained.established = true ∧
    right.claimRetained.established false = true ∧ openGuard confused.encumbranceRetained ∧
    (confused.encumbranceRetained.gaps.any (·.evidence == .disputed)) = true := by decide

private def paymentCase (f : PaymentSubstitute.Facts) (description : String)
    (additional : List Premise := []) : PackageCase :=
  ⟨f.claim.key.scope.caseId, description, f.rules, some f.claim.legacy.scope.asOf, additional, []⟩

private def mergerCase (f : Merger.Facts) (description : String) : PackageCase :=
  ⟨f.key.scope.caseId, description, f.rules, some f.legacy.scope.asOf, [], []⟩

def cases : List PackageCase := [
  paymentCase (fromClaim "V2173-drehbank-geleistet-und-im-nachlass")
    "Die vermachte Herausgabeforderung wurde vor dem Erbfall erfüllt. Genau die geleistete Drehbank ist noch im Nachlass.",
  paymentCase (adjustEstate (fromClaim "V2173-drehbank-nicht-mehr-im-nachlass") .no)
    "Die geleistete Drehbank ist beim Erbfall nachweislich aus dem Nachlass ausgeschieden.",
  paymentCase (adjustPayment (fromClaim "V2173-leistung-erst-nach-erbfall") (Observed.at 34))
    "Die auf die Forderung erbrachte Leistung wurde erst nach dem Erbfall bewirkt.",
  paymentCase (adjustPayment (fromClaim "V2173-reihenfolge-der-leistung-offen") (Observed.at 30))
    "Die Akte weist dieselbe Zeitmarke für Leistung und Erbfall aus. Die Reihenfolge ist offen.",
  paymentCase ({ fromClaim "V2173-geldsumme-ohne-bargeld-im-nachlass" true with contents := none })
    "38500 Cent wurden vor dem Erbfall auf die vermachte Geldforderung geleistet. Im Nachlass befindet sich kein Bargeld."
    [⟨"Entsprechendes Bargeld befindet sich beim Erbfall im Nachlass", .no, .casePremise, [moneySource]⟩],
  paymentCase (adjustPayment (fromClaim "V2173-geldforderung-unbezahlt" true) .absent)
    "Die vermachte Geldforderung war beim Erbfall nachweislich noch nicht bezahlt.",
  paymentCase (let f := fromClaim "V2173-fremde-auslegung-der-geldsumme" true
    { f with direction := f.direction.map fun (r : PaymentSubstitute.DirectionReview) =>
      { r with operation := "Andere Tilgung" } })
    "Der vorgelegte Auslegungsbefund betrifft eine andere Zahlung.",
  mergerCase (mergedClaim "V2175-vereinigung-von-forderung-und-schuld")
    "Der Schuldner der vermachten Forderung wird Erbe. Die Forderung erlischt durch genau diese Vereinigung.",
  mergerCase (mergedClaim "V2175-schuldner-ist-eine-andere-person" "Amir")
    "Ein Dritter ist Schuldner. Die Vereinigung von Forderung und Schuld beim Erben ist für diese Forderung ausgeschlossen.",
  mergerCase (let f := mergedClaim "V2175-erloeschen-aus-anderem-grund"
    { f with merger := some ⟨f.key, "Erbfall Ella", 30, .otherExtinction .yes⟩ })
    "Der Erlöschensgrund war eine Erlassvereinbarung. Der Erbfall führte keine für den Ausschnitt maßgebliche Vereinigung herbei.",
  mergerCase (mergedCharge "V2175-vereinigung-mit-belasteter-sache" (.thing "Flur 18, Blatt 37"))
    "Das vermachte Recht belastete die Sache des Erben. Es erlosch rechtlich durch die Vereinigung infolge des Erbfalls.",
  mergerCase (mergedCharge "V2175-vereinigung-mit-belastetem-recht" (.right "Vererbliches Erbbaurecht A2"))
    "Das vermachte Recht belastete das Erbbaurecht des Erben. Die Rechtsakte ordnet das Erlöschen der Vereinigung beim Erbfall zu.",
  mergerCase (let f := mergedCharge "V2175-vereinigung-zeitlich-offen" (.right "Vererbliches Erbbaurecht A2")
    { f with merger := some ⟨f.key, "Späterer Vorgang", 34, .legalUnion .rightAndBurden .yes⟩ })
    "Die Vereinigung ist für einen späteren Vorgang beurteilt. Die Zuordnung zum Erbfall bleibt offen."
]

end Examples

def package : Package := ⟨"testamentary-legacy-claims-and-substitution",
  "Vermachte Forderungen nach Erfüllung oder Vereinigung (§§ 2173 und 2175 BGB)", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryLegacyClaimsAndSubstitution
