import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.Possession
import GermanLegalLean.Statutes.BGB.Limitation

namespace GermanLegalLean.BGB.AccessionAndProcessing

open AvoidanceGrounds (Moment Observation)
open Limitation (Finding)

def landSource := "bgb.946.1.land-accession"
def sharesSource := "bgb.947.1.1.ownership-shares"
def valuesSource := "bgb.947.1.1.value-at-connection"
def principalSource := "bgb.947.2.1.principal-thing"
def mixtureSource := "bgb.948.1.1.inseparable-mixture"
def costsSource := "bgb.948.2.1.disproportionate-separation-cost"
def exhaustedSource := "bgb.949.1.extinction-of-prior-rights"
def shareContinuesSource := "bgb.949.2.replacement-share"
def extendSource := "bgb.949.3.right-extends-to-addition"
def makerSource := "bgb.950.1.1.manufacturer-ownership"
def valueExceptionSource := "bgb.950.1.1.significantly-lower-value"
def surfaceSource := "bgb.950.1.2.surface-treatment"
def materialRightsSource := "bgb.950.2.1.extinction-of-material-rights"
def compensationSource := "bgb.951.1.1.monetary-compensation"
def noRestorationSource := "bgb.951.1.2.no-restoration-under-this-rule"
def otherClaimsSource := "bgb.951.2.1.delict-expenses-and-removal"
def removalSource := "bgb.951.2.2.removal-even-by-other-person"

structure Context where
  id : String
  result : Possession.Thing
  event : Observation
  asOf : Moment
  applies : Evidence := .unknown
  valueUnit : String := "EUR"
  deriving Repr

def Context.guard (c : Context) : Guard := .all [c.result.identified,
  c.event.seen c.asOf "Maßgebliches Ereignis der Sachveränderung",
  .fact "Zeitliche und sachliche Anwendbarkeit" c.applies]

private def branch {α : Type} (c : Context) (id : String) (sources : List String)
    (outcome : α) (guard : Guard) (subject : String := c.result.id) : Branch α :=
  ⟨id, sources, subject, outcome, guard, c.event.when?.bind Moment.tick?⟩

private def sameMoment (left right : Moment) : Bool :=
  left.noLaterThan right && right.noLaterThan left

structure Quote where
  amount : Nat
  unit : String
  atTime : Moment
  deriving Repr

abbrev Value := Finding Quote

structure Input where
  thing : Possession.Thing
  owner : String
  ownerEstablished : Evidence := .unknown
  value : Value := .unknown
  positiveValue : Evidence := .unknown
  deriving Repr

def Input.title (input : Input) (sources : List String) : Guard := .all [
  .check "Bisheriger Alleineigentümer ist bezeichnet" !input.owner.isEmpty,
  .fact s!"{input.owner} war vor der Sachveränderung Alleineigentümer von {input.thing.id}"
    input.ownerEstablished sources]

private def merge : Evidence → Evidence → Evidence
  | .unknown, evidence | evidence, .unknown => evidence
  | .yes, .yes => .yes
  | .no, .no => .no
  | _, _ => .disputed

private def checkedQuote (c : Context) (value : Value) : Finding Nat :=
  match c.event, value with
  | .occurred date, .known quote =>
    if !c.valueUnit.isEmpty && quote.unit == c.valueUnit && sameMoment quote.atTime date then
      .known quote.amount else .disputed
  | .disputed, _ | _, .disputed => .disputed
  | _, .absent => .absent
  | _, _ => .unknown

private def inputPositive (c : Context) (input : Input) : Evidence :=
  match checkedQuote c input.value with
  | .known amount => merge input.positiveValue (if amount > 0 then .yes else .no)
  | .unknown => input.positiveValue
  | .absent => merge input.positiveValue .no
  | .disputed => input.positiveValue

structure Fraction where
  numerator : Nat
  denominator : Nat
  deriving BEq, DecidableEq, Repr

structure Share where
  person : String
  fraction : Fraction
  deriving BEq, DecidableEq, Repr

structure ReplacementShare where
  component : String
  person : String
  fraction : Fraction
  deriving BEq, DecidableEq, Repr

structure ShareDistribution where
  owners : List Share
  replacements : List ReplacementShare
  deriving BEq, DecidableEq, Repr

private def priorOwners (inputs : List Input) : List String := (inputs.map (·.owner)).eraseDups

/-- Positive values in one unit at the legally relevant date. Keeping the
    common denominator makes the correspondence with individual source things explicit. -/
def calculateShares (c : Context) (inputs : List Input) : Finding ShareDistribution :=
  let quotes := inputs.map fun input => checkedQuote c input.value
  if quotes.any (fun quote => quote.evidence == .disputed) then .disputed
  else if quotes.any (fun quote => quote.evidence == .no) then .absent
  else match quotes.mapM Finding.value? with
  | none => .unknown
  | some amounts =>
    if amounts.isEmpty || amounts.any (· == 0) then .absent else
    let pairs := inputs.zip amounts
    let total := amounts.sum
    let owners := (priorOwners inputs).map fun owner =>
      let totalOfOwner := ((pairs.filter (fun pair => pair.1.owner == owner)).map (·.2)).sum
      ⟨owner, ⟨totalOfOwner, total⟩⟩
    let replacements := pairs.map fun (input, amount) =>
      ⟨input.thing.id, input.owner, ⟨amount, total⟩⟩
    .known ⟨owners, replacements⟩

inductive Route where
  | land | connected | mixture | processing
  deriving BEq, DecidableEq, Repr

inductive Ownership where
  | sole (person : String)
  | shares (persons : List String)
  deriving BEq, DecidableEq, Repr

def Ownership.persons : Ownership → List String
  | .sole person => [person]
  | .shares persons => persons

structure Allocation where
  route : Route
  result : String
  event : Observation
  ownership : Ownership
  inputs : List Input
  /-- Identifier of an object whose ownership already continues as the leading title. -/
  continuing : Option String := none
  distribution : Finding ShareDistribution := .absent
  deriving Repr

private def allocation (c : Context) (route : Route) (ownership : Ownership) (inputs : List Input)
    (continuing : Option String := none) (shares : Finding ShareDistribution := .absent) : Allocation :=
  ⟨route, c.result.id, c.event, ownership, inputs, continuing, shares⟩

def basicInputs (c : Context) (inputs : List Input) (complete : Evidence) (minimum : Nat)
    (refs : List String) : Guard :=
  let keys := inputs.map (·.thing.id)
  .all ([c.guard, .fact "Alle betroffenen Ausgangssachen sind berücksichtigt" complete refs,
    .check "Ausgangssachen sind ausreichend zahlreich, verschieden und vom Ergebnis unterschieden"
      (minimum ≤ inputs.length && keys.eraseDups.length == keys.length && !keys.contains c.result.id)] ++
    inputs.flatMap (fun input => [input.thing.identified, input.thing.isKind .movable (refs.headD sharesSource)]))

private def component (part whole : String) (kind : Objects.WholeKind) (facts : Objects.ComponentFacts) : Guard :=
  .all [.check "Bestandteil und Gesamtsache entsprechen der bezeichneten Verbindung"
      (facts.part == part && facts.main == whole && facts.mainKind == kind),
    .any (((Objects.componentRules facts).filter (fun rule => rule.outcome == .essentialComponent)).map (·.guard))]

structure LandConnection where
  land : Input
  addition : Input
  relation : Objects.ComponentFacts
  deriving Repr

def landAllocation (c : Context) (facts : LandConnection) : Branch Allocation :=
  let sources := [landSource]
  let guard := .all [c.guard, facts.land.thing.identified, facts.addition.thing.identified,
    .check "Eigentum erstreckt sich am bezeichneten Grundstück" (c.result.id == facts.land.thing.id),
    c.result.isKind .land landSource, facts.land.thing.isKind .land landSource,
    facts.addition.thing.isKind .movable landSource, facts.land.title sources,
    component facts.addition.thing.id facts.land.thing.id .land facts.relation]
  branch c "946-land-owner" sources
    (allocation c .land (.sole facts.land.owner) [facts.land, facts.addition] (some facts.land.thing.id)) guard

inductive Principal where
  | identified (thing : String) | none | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure JoinedInput where
  input : Input
  relation : Objects.ComponentFacts
  deriving Repr

structure Connection where
  inputs : List JoinedInput
  complete : Evidence := .unknown
  principal : Principal := .unknown
  deriving Repr

structure Mixture where
  inputs : List Input
  complete : Evidence := .unknown
  principal : Principal := .unknown
  mixedOrBlended : Evidence := .unknown
  inseparable : Evidence := .unknown
  disproportionateCost : Evidence := .unknown
  deriving Repr

private def principalFact (principal : Principal) (keys : List String) (candidate : Option String) : Evidence :=
  match principal with
  | .none => if candidate.isNone then .yes else .no
  | .identified id =>
    if !keys.contains id then .disputed else if candidate == some id then .yes else .no
  | .unknown => .unknown
  | .disputed => .disputed

private def movableAllocations (c : Context) (route : Route) (inputs : List Input) (principal : Principal)
    (base : Guard) (priorRefs : List String) : List (Branch Allocation) :=
  let keys := inputs.map (·.thing.id)
  let owners := priorOwners inputs
  let commonOwnership := .all (inputs.map (·.title [sharesSource]))
  let oneOwner := .all [commonOwnership, .check "Derselbe bisherige Alleineigentümer für sämtliche Ausgangssachen"
    (owners.length == 1)]
  let distinct := .check "Mehrere bisherige Eigentümer" (owners.length > 1)
  let quotes := calculateShares c inputs
  let common := branch c "947-all-from-one-owner" (priorRefs ++ [sharesSource])
    (allocation c route (.sole (owners.headD "")) inputs) (.all [base, oneOwner])
  let byShares := branch c "947-shares" (priorRefs ++ [sharesSource, valuesSource])
    (allocation c route (.shares owners) inputs none quotes) (.all [base, commonOwnership, distinct,
      .fact "Keine der Ausgangssachen ist Hauptsache" (principalFact principal keys none) [principalSource],
      .all (inputs.map fun input => .fact s!"Positiver Wert der Ausgangssache {input.thing.id}"
        (inputPositive c input) [valuesSource])])
  let byPrincipal := inputs.map fun input => branch c s!"947-principal-{input.thing.id}"
    (priorRefs ++ [principalSource]) (allocation c route (.sole input.owner) inputs (some input.thing.id))
    (.all [base, input.title [principalSource],
      .fact s!"{input.thing.id} ist die Hauptsache" (principalFact principal keys (some input.thing.id)) [principalSource]])
  [common, byShares] ++ byPrincipal

def connectionAllocations (c : Context) (facts : Connection) : List (Branch Allocation) :=
  let inputs := facts.inputs.map (·.input)
  let base := .all [basicInputs c inputs facts.complete 2 [sharesSource], c.result.isKind .movable sharesSource,
    .all (facts.inputs.map fun part => component part.input.thing.id c.result.id .thing part.relation)]
  movableAllocations c .connected inputs facts.principal base []

def mixtureQualifying (facts : Mixture) : Guard := .all [
  .fact "Bezeichnete Sachen werden vermischt oder vermengt" facts.mixedOrBlended [mixtureSource],
  .any [.fact "Ausgangssachen untrennbar vermischt oder vermengt" facts.inseparable [mixtureSource],
    .fact "Trennung erfordert unverhältnismäßige Kosten" facts.disproportionateCost [costsSource]]]

def mixtureAllocations (c : Context) (facts : Mixture) : List (Branch Allocation) :=
  let sources := [mixtureSource, costsSource]
  let base := .all [basicInputs c facts.inputs facts.complete 2 sources, c.result.isKind .movable mixtureSource,
    mixtureQualifying facts]
  movableAllocations c .mixture facts.inputs facts.principal base sources

inductive Method where
  | processing | transformation | writing | drawing | painting | printing | engraving | analogousSurface
  deriving BEq, DecidableEq, Repr

def Method.isSurface : Method → Bool
  | .processing | .transformation => false
  | _ => true

structure Processing where
  materials : List Input
  complete : Evidence := .unknown
  manufacturer : String
  producerIdentified : Evidence := .unknown
  method : Method
  workPerformed : Evidence := .unknown
  similarSurface : Evidence := .unknown
  newMovableThing : Evidence := .unknown
  processingValue : Value := .unknown
  materialValue : Value := .unknown
  substantiallyLower : Evidence := .unknown
  deriving Repr

def lowerProcessingValue (c : Context) (facts : Processing) : Evidence :=
  match checkedQuote c facts.processingValue, checkedQuote c facts.materialValue with
  | .disputed, _ | _, .disputed => .disputed
  | .known processing, .known material =>
    if processing ≥ material then merge facts.substantiallyLower .no else facts.substantiallyLower
  | _, _ => facts.substantiallyLower

private def surfaceOrWork (facts : Processing) : Guard :=
  let refs := if facts.method.isSurface then [surfaceSource] else [makerSource]
  let analogy := if facts.method == .analogousSurface then
    .fact "Bearbeitung ist eine rechtlich vergleichbare Oberflächenbearbeitung" facts.similarSurface refs
    else .top
  .all [.fact "Bezeichnete Verarbeitung, Umbildung oder Oberflächenbearbeitung tatsächlich vorgenommen"
    facts.workPerformed refs, analogy]

private def manufactureBase (c : Context) (facts : Processing) : Guard :=
  .all [basicInputs c facts.materials facts.complete 1 [makerSource], c.result.isKind .movable makerSource,
    .check "Hersteller ist bezeichnet" !facts.manufacturer.isEmpty,
    .fact "Die Sache ist dem bezeichneten Hersteller zuzurechnen" facts.producerIdentified [makerSource],
    surfaceOrWork facts,
    .fact "Eine neue bewegliche Sache wurde hergestellt" facts.newMovableThing [makerSource]]

def processingAllocation (c : Context) (facts : Processing) : Branch Allocation :=
  let refs := [makerSource, valueExceptionSource] ++ if facts.method.isSurface then [surfaceSource] else []
  branch c "950-manufacturing" refs (allocation c .processing (.sole facts.manufacturer) facts.materials)
    (.all [manufactureBase c facts,
      .deny (.fact "Verarbeitungs- oder Umbildungswert ist gegenüber dem Stoffwert erheblich geringer"
        (lowerProcessingValue c facts) [valueExceptionSource])])

def processingQualifications (c : Context) (facts : Processing) : List (Branch String) :=
  let exception := branch c "950-lower-value" [valueExceptionSource]
    "Der erheblich geringere Verarbeitungswert schließt den geprüften Eigentumserwerb nach § 950 aus."
    (.all [manufactureBase c facts,
      .fact "Verarbeitungs- oder Umbildungswert ist erheblich geringer" (lowerProcessingValue c facts)
        [valueExceptionSource]])
  let surface := if facts.method.isSurface then
    [branch c "950-surface-is-processing" [surfaceSource]
      "Die bezeichnete Bearbeitung der Oberfläche ist Verarbeitung im Sinne des § 950 Abs. 1 Satz 2."
      (.all [c.guard, surfaceOrWork facts])] else []
  exception :: surface

inductive Operation where
  | land (facts : LandConnection)
  | connection (facts : Connection)
  | mixture (facts : Mixture)
  | processing (facts : Processing)
  deriving Repr

def ownerRules (c : Context) : Operation → List (Branch Allocation)
  | .land facts => [landAllocation c facts]
  | .connection facts => connectionAllocations c facts
  | .mixture facts => mixtureAllocations c facts
  | .processing facts => [processingAllocation c facts]

structure ExistingRight where
  id : String
  holder : String
  formerThing : String
  existed : Evidence := .unknown
  suitableForExtension : Evidence := .unknown
  deriving Repr

inductive RightState where
  | extinguished | continuesOnShare | extendsToAddition
  deriving BEq, DecidableEq, Repr

structure RightEffect where
  state : RightState
  original : String
  result : String
  replacement : Option ReplacementShare := none
  additions : List String := []
  deriving Repr

private def scopedAllocation (c : Context) (found : Branch Allocation) : Guard :=
  let event := match found.outcome.event, c.event with
    | .occurred actual, .occurred expected => .check "Eigentumswirkung und Sachveränderung haben denselben Zeitbezug"
        (sameMoment actual expected)
    | .disputed, _ | _, .disputed => .fact "Zeitbezug der Eigentumswirkung" .disputed
    | _, _ => .fact "Zeitbezug der Eigentumswirkung" .unknown
  .all [c.guard, found.guard, .check "Eigentumswirkung gilt der bezeichneten Ergebnissache"
    (found.outcome.result == c.result.id), event]

def exactDistribution (c : Context) (allocation : Branch Allocation) : List (Branch (Finding ShareDistribution)) :=
  match allocation.outcome.ownership with
  | .sole _ => []
  | .shares _ => [branch c (allocation.id ++ "-fractions") (allocation.sources ++ [valuesSource]).eraseDups
      allocation.outcome.distribution (.all [scopedAllocation c allocation,
        .fact "Vergleichbare Ausgangswerte zur Sachveränderung" allocation.outcome.distribution.evidence [valuesSource]])]

def propertyRightEffects (c : Context) (found : Branch Allocation) (right : ExistingRight) : List (Branch RightEffect) :=
  match found.outcome.inputs.find? (fun input => input.thing.id == right.formerThing) with
  | none => []
  | some original =>
    let result := found.outcome
    let prior := .all [scopedAllocation c found, .check "Altes Recht und Rechtsinhaber sind bezeichnet"
      (!right.id.isEmpty && !right.holder.isEmpty),
      .fact "Bezeichnetes sonstiges Recht bestand an genau dieser Ausgangssache" right.existed]
    match result.route, result.ownership with
    | .processing, _ =>
      [branch c (found.id ++ "-material-right-extinct") [materialRightsSource]
        ⟨.extinguished, right.formerThing, result.result, none, []⟩ prior right.id]
    | _, .shares _ =>
      let replacement := result.distribution.value?.bind (fun values =>
        values.replacements.find? (fun share => share.component == right.formerThing))
      [branch c (found.id ++ "-right-follows-share") [shareContinuesSource]
        ⟨.continuesOnShare, right.formerThing, result.result, replacement, []⟩
        (.all [prior, original.title [shareContinuesSource]]) right.id]
    | _, .sole winner =>
      let sameOwner := .check "Bisheriger Eigentümer der belasteten Sache wurde Alleineigentümer"
        (original.owner == winner)
      let ownership := original.title [exhaustedSource, extendSource]
      let additions := (result.inputs.map (·.thing.id)).filter (· != right.formerThing)
      [branch c (found.id ++ "-right-extinct") [exhaustedSource]
        ⟨.extinguished, right.formerThing, result.result, none, []⟩
        (.all [prior, ownership, .deny sameOwner]) right.id,
       branch c (found.id ++ "-right-extends") [extendSource]
        ⟨.extendsToAddition, right.formerThing, result.result, none, additions⟩
        (.all [prior, ownership, sameOwner,
          .fact "Das Recht kann sich auf die bezeichnete hinzutretende Sache erstrecken"
            right.suitableForExtension [extendSource]]) right.id]

inductive LostInterest where
  | ownership (formerThing : String)
  | right (formerThing rightId : String)
  deriving DecidableEq, Repr

structure Reimbursement where
  claimant : String
  beneficiary : String
  interest : LostInterest
  gainedThroughChange : Evidence := .unknown
  atClaimantExpense : Evidence := .unknown
  withoutLegalGround : Evidence := .unknown
  enrichmentRecoveryPermitted : Evidence := .unknown
  deriving Repr

inductive CompensationEffect where
  | monetaryClaim | noRestoration | otherClaimsUnaffected | removalPermitted
  deriving BEq, DecidableEq, Repr

private def lossOfRight (c : Context) (acquired : Branch Allocation) (rights : List ExistingRight)
    (claim : Reimbursement) : Guard :=
  match claim.interest with
  | .ownership former => match acquired.outcome.inputs.find? (fun input => input.thing.id == former) with
    | none => .bottom
    | some input =>
      let losesSoleOwnership := match acquired.outcome.ownership with
        | .sole winner => winner != claim.claimant
        | .shares _ => true
      .all [input.title [compensationSource],
        .check "Anspruchsteller ist der bisherige Eigentümer" (input.owner == claim.claimant),
        .check "Bisheriges Alleineigentum geht in dieser Rechtsänderung verloren"
          (acquired.outcome.continuing != some former && losesSoleOwnership)]
  | .right former id => match rights.filter (fun right =>
      right.id == id && right.formerThing == former && right.holder == claim.claimant) with
    | [] => .bottom
    | [right] => .any (((propertyRightEffects c acquired right).filter
        (fun effect => effect.outcome.state == .extinguished)).map (·.guard))
    | _ => .fact "Mehrfachbelege zum selben Recht" .disputed [compensationSource]

def compensationRules (c : Context) (acquired : Branch Allocation) (rights : List ExistingRight)
    (claim : Reimbursement) : List (Branch CompensationEffect) :=
  let legalLoss := .all [scopedAllocation c acquired, lossOfRight c acquired rights claim,
    .check "Anspruchsteller des Ersatzbegehrens ist bezeichnet" !claim.claimant.isEmpty]
  let enrichment := .all [
    .check "Begünstigter ist eine bezeichnete andere Person mit neuer Eigentumslage"
      (claim.claimant != claim.beneficiary && !claim.beneficiary.isEmpty &&
        acquired.outcome.ownership.persons.contains claim.beneficiary),
    .fact "Begünstigter hat durch genau diese Rechtsänderung etwas erlangt"
      claim.gainedThroughChange [compensationSource],
    .fact "Erlangtes geht auf Kosten dieser Person" claim.atClaimantExpense [compensationSource],
    .fact "Erlangtes ohne rechtlichen Grund" claim.withoutLegalGround [compensationSource],
    .fact "Bereicherungsrechtliche Anspruchsvoraussetzungen und Begrenzungen geprüft"
      claim.enrichmentRecoveryPermitted [compensationSource]]
  [branch c (acquired.id ++ "-951-money") [compensationSource] .monetaryClaim
      (.all [legalLoss, enrichment]) claim.claimant,
   branch c (acquired.id ++ "-951-no-restoration") [noRestorationSource] .noRestoration
      legalLoss claim.claimant,
   branch c (acquired.id ++ "-951-other-claims") [otherClaimsSource] .otherClaimsUnaffected
      legalLoss claim.claimant]

structure Removal where
  appearsFor : String
  installation : String
  principalOwner : String
  ownerFacingRightEstablished : Evidence := .unknown
  allOtherRequirements : Evidence := .unknown
  connectedByPrincipalPossessor : Evidence := .unknown
  deriving Repr

def removalRule (c : Context) (acquired : Branch Allocation) (removal : Removal) : Branch CompensationEffect :=
  let applicable := acquired.outcome.route == .land || acquired.outcome.route == .connected
  branch c (acquired.id ++ "-951-removal") [removalSource, otherClaimsSource] .removalPermitted
    (.all [scopedAllocation c acquired,
      .check "Verbindung mit einem Grundstück oder beweglichen Sachen gemäß § 946 oder § 947" applicable,
      .check "Einrichtung, Antragsteller und betroffener Eigentümer gehören zu diesem Sachverhalt"
        (!removal.appearsFor.isEmpty && removal.appearsFor != removal.principalOwner &&
          (acquired.outcome.inputs.any (fun input => input.thing.id == removal.installation)) &&
          acquired.outcome.ownership.persons.contains removal.principalOwner),
      .fact "Wegnahmerecht des Besitzers gegenüber diesem Eigentümer nach den einschlägigen Vorschriften"
        removal.ownerFacingRightEstablished [removalSource],
      .fact "Weitere Voraussetzungen der Wegnahme sind im Fall erfüllt"
        removal.allOtherRequirements [removalSource]]) removal.appearsFor

private def fractionText (fraction : Fraction) : String := s!"{fraction.numerator}/{fraction.denominator}"

private def allocationText (result : Allocation) : String :=
  match result.ownership with
  | .sole owner => s!"{owner} hat Alleineigentum an {result.result}."
  | .shares owners => s!"{String.intercalate ", " owners} sind Miteigentümer von {result.result}."

private def distributionText : Finding ShareDistribution → String
  | .known shares => "Eigentumsquoten " ++ String.intercalate ", " (shares.owners.map fun share =>
      s!"{share.person} {fractionText share.fraction}")
  | .unknown => "Wertverhältnis zur maßgeblichen Zeit bleibt offen."
  | .absent => "Eine erforderliche positive und vergleichbare Bewertung fehlt."
  | .disputed => "Bewertungsangaben sind widersprüchlich oder passen zeitlich beziehungsweise sachlich nicht zusammen."

private def rightText (result : RightEffect) : String :=
  match result.state with
  | .extinguished => s!"Das Recht an {result.original} erlischt."
  | .continuesOnShare => match result.replacement with
    | some share => s!"Das Recht bleibt am Ersatzanteil {fractionText share.fraction} aus {result.original} bestehen."
    | none => s!"Das Recht bleibt am Ersatzanteil aus {result.original} bestehen. Seine Quote bleibt offen."
  | .extendsToAddition =>
    s!"Das Recht erstreckt sich auf die hinzutretenden Sachen {String.intercalate ", " result.additions}."

private def compensationText : CompensationEffect → String
  | .monetaryClaim => "Vergütung in Geld ist im geprüften Bereicherungsverhältnis dem Grunde nach geschuldet."
  | .noRestoration => "§ 951 Abs. 1 gewährt keinen Anspruch auf Wiederherstellung des früheren Zustands."
  | .otherClaimsUnaffected => "Deliktischer Schadensersatz, Verwendungsersatz und ein Wegnahmerecht bleiben gesondert prüfbar."
  | .removalPermitted => "Wegnahme ist unter den bezeichneten Vorschriften über das Recht des Besitzers gegenüber dem Eigentümer zulässig."

def demoCase (description : String) (c : Context) (operation : Operation)
    (rights : List ExistingRight := []) (claim : Option Reimbursement := none) (removal : Option Removal := none) :
    PackageCase :=
  let owners := ownerRules c operation
  let shares := owners.flatMap (exactDistribution c)
  let propertyRights := rights.flatMap fun right => owners.flatMap fun owner => propertyRightEffects c owner right
  let claims := claim.toList.flatMap fun claim => owners.flatMap fun owner => compensationRules c owner rights claim
  let removals := removal.toList.flatMap fun removal => owners.map fun owner => removalRule c owner removal
  let qualifications := match operation with
    | .processing facts => processingQualifications c facts
    | _ => []
  let premises := removal.toList.map fun removal =>
    ⟨"Verbindung durch den Besitzer der Hauptsache vorgenommen", removal.connectedByPrincipalPossessor,
      Basis.casePremise, [removalSource]⟩
  ⟨c.id, description, owners.map (Branch.map allocationText) ++ shares.map (Branch.map distributionText) ++
    propertyRights.map (Branch.map rightText) ++ qualifications ++
    claims.map (Branch.map compensationText) ++ removals.map (Branch.map compensationText),
    c.asOf.tick?, premises,
    ["Der Fall behandelt Eigentumswirkung, Fortbestand einzelner Rechte und Ersatzbegehren für den bezeichneten Sachverhalt."]⟩

private def calendarDay : Limitation.Date := ⟨2026, 8, 24, by decide⟩

private def atSecond (second : Fin 86400) : Moment := ⟨calendarDay, second⟩

private def stamp := atSecond 10

private def material (thing owner : String) (value : Nat) : Input :=
  ⟨⟨thing, .movable⟩, owner, .yes, .known ⟨value, "EUR", stamp⟩, .yes⟩

private def ctx (id : String) (thing : String := "Gesamtsache") (kind : Possession.ThingKind := .movable) : Context :=
  ⟨id, ⟨thing, kind⟩, .occurred stamp, atSecond 20, .yes, "EUR"⟩

private def individualParts (part main : String) (kind : Objects.WholeKind) : Objects.ComponentFacts := {
  part, main, mainKind := kind, partIsItem := .yes, actuallyPart := .yes,
  necessarilyDestructiveOrAlteredBySeparation := .yes, fixedToLand := .yes,
  landProductAttached := .no, seedSown := .no, plantPlanted := .no, insertedForConstruction := .no,
  temporaryLandPurpose := .no, structureByEntitledHolderOfRightOnOthersLand := .no,
  temporaryBuildingPurpose := .no }

private def landContext := ctx "V-946-LAND" "Grundstück" .land

private def landFacts : LandConnection := ⟨⟨⟨"Grundstück", .land⟩, "A", .yes, .unknown, .unknown⟩,
  material "Anlage" "B" 50, individualParts "Anlage" "Grundstück" .land⟩

private def ingredients : List Input := [material "a" "A" 40, material "b" "B" 40, material "c" "A" 20]

private def connect (inputs : List Input) (principal : Principal := .none) : Connection :=
  ⟨inputs.map (fun input => ⟨input, individualParts input.thing.id "Gesamtsache" .thing⟩), .yes, principal⟩

private def highValueB : List Input := [material "a" "A" 20, material "b" "B" 80]

private def ratioUnknown : List Input := (material "b" "B" 40) ::
  [{ material "a" "A" 60 with value := .unknown }]

private def wrongQuoteDate : List Input := (material "b" "B" 40) ::
  [{ material "a" "A" 60 with value := .known ⟨60, "EUR", atSecond 5⟩ }]

private def mixture : Mixture := ⟨ingredients, .yes, .none, .yes, .no, .yes⟩

private def normalProcessing : Processing := {
  materials := ingredients, complete := .yes, manufacturer := "H", producerIdentified := .yes,
  method := .processing, workPerformed := .yes, newMovableThing := .yes,
  processingValue := .known ⟨120, "EUR", stamp⟩, materialValue := .known ⟨100, "EUR", stamp⟩ }

private def lower : Processing := { normalProcessing with
  processingValue := .known ⟨10, "EUR", stamp⟩, substantiallyLower := .yes }

private def surfaceCases : List (String × String × Method) := [
  ("V-950-WRITING", "Schreiben", .writing), ("V-950-DRAWING", "Zeichnen", .drawing),
  ("V-950-PAINTING", "Malen", .painting), ("V-950-PRINTING", "Drucken", .printing),
  ("V-950-ENGRAVING", "Gravieren", .engraving), ("V-950-ANALOG", "Ähnliche Oberflächenbearbeitung", .analogousSurface)]

private def oldRight (id object : String) (holder : String := "X") : ExistingRight :=
  ⟨id, holder, object, .yes, .yes⟩

private def replacementOnC := oldRight "R" "c"
private def compensation : Reimbursement := ⟨"B", "A", .ownership "Anlage", .yes, .yes, .yes, .yes⟩
private def installation := ("Anlage" : String)

private def detachment (object : String) (actor : Evidence := .no) : Removal :=
  ⟨"B", object, "A", .yes, .yes, actor⟩

def package : Package := ⟨"accession-and-processing", "Verbindung, Vermischung, Verarbeitung und Ausgleich (§§ 946–951 BGB)", [
  demoCase "Eine Anlage wird wesentlicher Bestandteil des Grundstücks. Rechte an Anlage und Grundstück werden getrennt geprüft."
    landContext (.land landFacts) [oldRight "R-Grund" "Grundstück", oldRight "R-Anlage" installation]
    (some compensation) (some (detachment installation)),
  demoCase "Die Anlage wird nur zu einem vorübergehenden Zweck mit dem Grundstück verbunden."
    (ctx "V-946-TEMPORARY" "Grundstück" .land)
    (.land { landFacts with relation := { landFacts.relation with temporaryLandPurpose := .yes } }),
  demoCase "Verbindung in Ausübung eines Rechts am fremden Grundstück."
    (ctx "V-946-FOREIGN-RIGHT" "Grundstück" .land)
    (.land { landFacts with relation := { landFacts.relation with structureByEntitledHolderOfRightOnOthersLand := .yes } }),
  demoCase "Drei Ausgangssachen, keine Hauptsache und vergleichbare Werte. Zwei Ausgangssachen gehören A."
    (ctx "V-947-SHARES") (.connection (connect ingredients)) [replacementOnC],
  demoCase "Sämtliche Ausgangssachen haben den gleichen bisherigen Alleineigentümer."
    (ctx "V-947-SINGLE-PREVIOUS-OWNER")
    (.connection (connect [material "a" "A" 60, material "b" "A" 40] .unknown)),
  demoCase "Die niedriger bewertete Sache a ist als Hauptsache rechtlich bestimmt. Das Recht an b erlischt."
    (ctx "V-947-PRINCIPAL") (.connection (connect highValueB (.identified "a")))
    [oldRight "R-a" "a", oldRight "R-b" "b"]
    (some { compensation with claimant := "X", interest := .right "b" "R-b" }) (some (detachment "b")),
  demoCase "Beide Ausgangswerte sind bekannt. Welche Sache Hauptsache ist, bleibt offen."
    (ctx "V-947-PRINCIPAL-UNKNOWN") (.connection (connect highValueB .unknown)),
  demoCase "Miteigentümer sind bestimmbar. Der positive Wert einer Sache ist belegt, sein Betrag offen."
    (ctx "V-947-VALUES-UNKNOWN") (.connection (connect ratioUnknown)),
  demoCase "Ein vor der Verbindung datierter Betrag eignet sich hier nicht zur Quotierung."
    (ctx "V-947-WRONG-DATE") (.connection (connect wrongQuoteDate)),
  demoCase "Technische Verbindung ohne wesentliche Bestandteile im Sinne des Modells."
    (ctx "V-947-NONESSENTIAL") (.connection { (connect highValueB) with inputs := (connect highValueB).inputs.map fun part =>
      { part with relation := { part.relation with necessarilyDestructiveOrAlteredBySeparation := .no } } }),
  demoCase "Untrennbare Vermischung. Trennungskosten sind offen."
    (ctx "V-948-INSEPARABLE") (.mixture { mixture with inseparable := .yes, disproportionateCost := .unknown }),
  demoCase "Trennung ist technisch möglich. Ihre Kosten sind unverhältnismäßig."
    (ctx "V-948-COSTS") (.mixture mixture),
  demoCase "Trennung ist technisch möglich. Die rechtliche Einordnung der Kosten ist offen."
    (ctx "V-948-COSTS-OPEN") (.mixture { mixture with disproportionateCost := .unknown }),
  demoCase "Weder Untrennbarkeit noch unverhältnismäßige Kosten sind gegeben."
    (ctx "V-948-SEPARABLE") (.mixture { mixture with disproportionateCost := .no }),
  demoCase "Untrennbar vermengte Sachen mit rechtlich bestimmter Hauptsache."
    (ctx "V-948-PRINCIPAL") (.mixture { mixture with inseparable := .yes, principal := .identified "b" }),
  demoCase "Neue bewegliche Sache. Hersteller und vergleichbare Verarbeitungs- und Stoffwerte sind bestimmt."
    (ctx "V-950-NEW") (.processing normalProcessing) [oldRight "Pfand" "a"],
  demoCase "Eine neue bewegliche Sache entsteht durch Umbildung der Stoffe."
    (ctx "V-950-TRANSFORMATION") (.processing { normalProcessing with method := .transformation }),
  demoCase "Verarbeitungswert ist nach belegter Wertung erheblich geringer."
    (ctx "V-950-LOWER") (.processing lower) [oldRight "Pfand" "a"],
  demoCase "Kleinerer Betrag ist belegt. Seine rechtliche Erheblichkeit bleibt offen."
    (ctx "V-950-LOWER-OPEN") (.processing { lower with substantiallyLower := .unknown }),
  demoCase "Feststellung erheblich geringeren Werts widerspricht den vergleichbaren Beträgen."
    (ctx "V-950-VALUE-DISPUTED") (.processing { normalProcessing with substantiallyLower := .yes }),
  demoCase "Oberflächenarbeit am vorhandenen Gegenstand. Eine neue bewegliche Sache entsteht nach der Fallfeststellung nicht."
    (ctx "V-950-SURFACE-ONLY") (.processing { normalProcessing with method := .painting, newMovableThing := .no }),
  demoCase "Rechtsverlust durch Grundstücksverbindung. Der Vorteil hat einen rechtlichen Grund."
    (ctx "V-951-LEGAL-GROUND" "Grundstück" .land) (.land landFacts) [] (some { compensation with withoutLegalGround := .no }),
  demoCase "Rechtsverlust durch Grundstücksverbindung. Bereicherungsrechtliche Begrenzung ist ungeklärt."
    (ctx "V-951-ENRICHMENT-OPEN" "Grundstück" .land) (.land landFacts) []
    (some { compensation with enrichmentRecoveryPermitted := .unknown }),
  demoCase "Begehrte Vergütung richtet sich gegen eine Person ohne belegte Begünstigung."
    (ctx "V-951-WRONG-BENEFICIARY" "Grundstück" .land) (.land landFacts) [] (some { compensation with beneficiary := "Y" }),
  demoCase "Das sonstige Recht bleibt am Ersatzanteil bestehen. Rechtsverlust dieses Rechts ist daher nicht belegt."
    (ctx "V-951-RIGHT-RETAINED") (.connection (connect ingredients)) [replacementOnC]
    (some { compensation with claimant := "X", interest := .right "c" "R" }),
  demoCase "Die beantragte Wegnahme betrifft eine Verbindung nach § 947, die eine andere Person bewirkt hat."
    (ctx "V-951-REMOVAL-OTHER-PERSON") (.connection (connect highValueB (.identified "a"))) [] none
    (some (detachment "b")),
  demoCase "Die besondere Wegnahmeregel setzt eine Verbindung nach § 946 oder § 947 voraus. Die Sache wurde vermischt."
    (ctx "V-951-MIXTURE-REMOVAL") (.mixture { mixture with principal := .identified "a" }) [] none
    (some (detachment "b"))] ++
  surfaceCases.map (fun (id, description, method) =>
    demoCase (description ++ " als Oberflächenbearbeitung mit belegter Herstellung einer neuen beweglichen Sache.")
      (ctx id) (.processing { normalProcessing with method, similarSurface := .yes }))⟩

private def ownersFound (c : Context) (operation : Operation) : List Ownership :=
  ((ownerRules c operation).filter (·.supported)).map (·.outcome.ownership)

private def ownerFraction (c : Context) (inputs : List Input) (person : String) : Option Fraction := do
  let shares ← (calculateShares c inputs).value?
  let share ← shares.owners.find? (·.person == person)
  return share.fraction

private def rightsFound (c : Context) (operation : Operation) (right : ExistingRight) : List RightEffect :=
  (((ownerRules c operation).flatMap (fun owner => propertyRightEffects c owner right)).filter (·.supported)).map
    (·.outcome)

private def rightStates (c : Context) (operation : Operation) (right : ExistingRight) : List RightState :=
  (rightsFound c operation right).map (·.state)

private def compensationFound (c : Context) (operation : Operation) (claim : Reimbursement)
    (rights : List ExistingRight := []) : List CompensationEffect :=
  (((ownerRules c operation).flatMap (fun owner => compensationRules c owner rights claim)).filter (·.supported)).map
    (·.outcome)

private def removalFound (c : Context) (operation : Operation) (request : Removal) : Bool :=
  (ownerRules c operation).any fun owner => (removalRule c owner request).supported

theorem landComponentCasesChecked :
    ownersFound landContext (.land landFacts) = [.sole "A"] ∧
    ownersFound landContext (.land { landFacts with relation := { landFacts.relation with temporaryLandPurpose := .yes } }) = [] ∧
    ownersFound landContext (.land { landFacts with relation :=
      { landFacts.relation with structureByEntitledHolderOfRightOnOthersLand := .yes } }) = [] := by decide

theorem sharesAndValuationCasesChecked :
    ownerFraction (ctx "W") ingredients "A" = some ⟨60, 100⟩ ∧
    ownerFraction (ctx "W") ingredients "B" = some ⟨40, 100⟩ ∧
    (calculateShares (ctx "W") wrongQuoteDate).evidence = .disputed ∧
    (calculateShares (ctx "W") ratioUnknown).evidence = .unknown ∧
    (ownersFound (ctx "W") (.connection (connect ratioUnknown))).length = 1 ∧
    ownersFound (ctx "W") (.connection (connect [material "a" "A" 60, material "b" "A" 40] .unknown)) =
      [.sole "A"] := by decide

theorem principalIsSeparateFromValuation :
    ownersFound (ctx "H") (.connection (connect highValueB (.identified "a"))) = [.sole "A"] ∧
    ownersFound (ctx "H") (.connection (connect highValueB .unknown)) = [] ∧
    ownersFound (ctx "H") (.connection (connect highValueB .none)) = [.shares ["A", "B"]] := by decide

theorem mixtureCasesChecked :
    (ownersFound (ctx "M") (.mixture mixture)).length = 1 ∧
    (ownersFound (ctx "M") (.mixture { mixture with inseparable := .yes, disproportionateCost := .unknown })).length = 1 ∧
    ownersFound (ctx "M") (.mixture { mixture with disproportionateCost := .no }) = [] ∧
    (mixtureQualifying { mixture with disproportionateCost := .unknown }).established false = false ∧
    ownersFound (ctx "M") (.mixture { mixture with principal := .identified "b" }) = [.sole "B"] := by decide

theorem replacementShareIsNotOwnersAggregate :
    (rightsFound (ctx "R") (.connection (connect ingredients)) replacementOnC).map
      (fun result => result.replacement.map (·.fraction)) = [some ⟨20, 100⟩] ∧
    ownerFraction (ctx "R") ingredients "A" = some ⟨60, 100⟩ ∧
    rightStates (ctx "R") (.connection (connect ratioUnknown)) (oldRight "R" "a") = [.continuesOnShare] :=
  by decide

theorem otherRightsCasesChecked :
    rightStates landContext (.land landFacts) (oldRight "RG" "Grundstück") = [.extendsToAddition] ∧
    rightStates landContext (.land landFacts) (oldRight "RA" "Anlage") = [.extinguished] ∧
    (rightsFound (ctx "R") (.connection (connect highValueB (.identified "a"))) (oldRight "R" "a")).map
      (·.additions) = [["b"]] ∧
    rightStates (ctx "R") (.connection (connect highValueB (.identified "a"))) (oldRight "R" "b") =
      [.extinguished] := by decide

theorem processingCasesChecked :
    ownersFound (ctx "V") (.processing normalProcessing) = [.sole "H"] ∧
    ownersFound (ctx "V") (.processing { normalProcessing with method := .transformation }) = [.sole "H"] ∧
    ownersFound (ctx "V") (.processing lower) = [] ∧
    lowerProcessingValue (ctx "V") { lower with substantiallyLower := .unknown } = .unknown ∧
    lowerProcessingValue (ctx "V") { normalProcessing with substantiallyLower := .yes } = .disputed ∧
    rightStates (ctx "V") (.processing normalProcessing) (oldRight "Pfand" "a") = [.extinguished] ∧
    rightStates (ctx "V") (.processing lower) (oldRight "Pfand" "a") = [] := by decide

theorem surfaceDoesNotReplaceNewThing :
    surfaceCases.all (fun (_, _, method) =>
      (processingAllocation (ctx "O") { normalProcessing with method, similarSurface := .yes }).supported) = true ∧
    ownersFound (ctx "O") (.processing { normalProcessing with method := .painting, newMovableThing := .no }) = [] ∧
    ((processingQualifications (ctx "O") { normalProcessing with method := .painting, newMovableThing := .no }).filter
      (·.supported)).map (·.id) = ["950-surface-is-processing"] := by decide

theorem compensationCasesChecked :
    compensationFound landContext (.land landFacts) compensation = [.monetaryClaim, .noRestoration, .otherClaimsUnaffected] ∧
    compensationFound landContext (.land landFacts) { compensation with withoutLegalGround := .no } =
      [.noRestoration, .otherClaimsUnaffected] ∧
    compensationFound landContext (.land landFacts) { compensation with beneficiary := "Y" } =
      [.noRestoration, .otherClaimsUnaffected] ∧
    compensationFound (ctx "R") (.connection (connect ingredients))
      { compensation with claimant := "X", interest := .right "c" "R" } [replacementOnC] = [] ∧
    compensationFound (ctx "R") (.connection (connect highValueB (.identified "a")))
      { compensation with claimant := "X", interest := .right "b" "R" } [oldRight "R" "b"] =
      [.monetaryClaim, .noRestoration, .otherClaimsUnaffected] := by decide

theorem removalCasesChecked :
    removalFound landContext (.land landFacts) (detachment installation .no) = true ∧
    removalFound (ctx "W") (.connection (connect highValueB (.identified "a"))) (detachment "b" .no) = true ∧
    removalFound (ctx "W") (.connection (connect highValueB (.identified "a"))) (detachment "b" .unknown) = true ∧
    removalFound (ctx "W") (.mixture { mixture with principal := .identified "a" }) (detachment "b" .no) = false :=
  by decide

end GermanLegalLean.BGB.AccessionAndProcessing
