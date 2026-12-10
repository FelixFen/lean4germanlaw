import GermanLegalLean.Statutes.BGB.CompulsoryShareAssessment
import GermanLegalLean.Statutes.BGB.EstatePartition

namespace GermanLegalLean.BGB.CompulsoryShareFarmValuation

open CompulsoryShareBasics (EstateKey EligibleClaimant estateKey fact gap emit)
open CompulsoryShareAssessment (ValuedPosition)
open EstatePartition.Instructions (FarmTakeover)
open PerformanceBreach (Occurrence)

abbrev jointSource := "bgb.2312.1.1.earnings-value-for-compulsory-share-after-exercised-farm-takeover"
abbrev priceSource := "bgb.2312.1.2.specified-farm-price-must-be-within-earnings-and-appraised-values"
abbrev soleSource := "bgb.2312.2.1.sole-heir-valuation-may-be-determined-by-the-testator"
abbrev protectedSource := "bgb.2312.3.1.farm-acquirer-must-belong-to-a-protected-class-under-section-2303"

structure FarmKey where
  estate : EstateKey
  farm : String
  inheritor : String
  deriving BEq, Repr

structure FarmAppraisal where
  farm : FarmKey
  referenceAtDeath : Tick
  currency : String
  annualSustainableIncome : Option Int
  earningsValue : Nat
  appraisedThreshold : Option Nat
  qualifiedEarningsValue : Evidence := .unknown
  qualifiedAppraisedThreshold : Evidence := .unknown
  deriving Repr

def FarmAppraisal.bound (v : FarmAppraisal) (f : FarmKey) : Guard := .all [
  .check "Ertragswert, Bezugsstichtag, Landgut und Währung sind dieser konkreten Erbfallakte zugeordnet"
    (v.farm == f && v.referenceAtDeath == f.estate.fallAt && !v.currency.isEmpty),
  fact jointSource "Der Ertragswert ist rechtlich und sachlich anhand der maßgeblichen Fortführung und bisherigen wirtschaftlichen Bestimmung des Landguts ermittelt"
    v.qualifiedEarningsValue]

inductive Instruction where
  | earns (will : String) (exactEffectiveInstruction : Evidence)
  | different (will : String) (price : Nat) (exactEffectiveInstruction : Evidence)
  | unknown | disputed
  deriving Repr

def Instruction.bound (i : Instruction) (source : String) : Guard :=
  match i with
  | .earns w e | .different w _ e => .all [
      .check "Die konkret wirksame Anordnung zum Landgut ist bezeichnet" !w.isEmpty,
      fact source "Die wirksame Verfügung legt genau für dieses Landgut und den bezeichneten Erwerber den Wertmaßstab fest" e]
  | .unknown => gap source "Wertmaßstab und Verfügungsinhalt sind für das konkrete Landgut festgestellt"
  | .disputed => fact source "Die genaue Anordnung zur Bewertung des Landguts ist streitig" .disputed

def Instruction.price (i : Instruction) (v : FarmAppraisal) : Option Nat :=
  match i with
  | .earns .. => some v.earningsValue
  | .different _ n _ =>
    if v.qualifiedAppraisedThreshold == .yes && v.earningsValue ≤ n && v.appraisedThreshold.any (n ≤ ·) then
      some n
    else none
  | _ => none

def Instruction.withinLimits (i : Instruction) (v : FarmAppraisal) : Guard :=
  match i with
  | .different _ n _ => .all [
      i.bound priceSource,
      .check "Der bestimmte Übernahmepreis erreicht mindestens den geprüften Ertragswert" (v.earningsValue ≤ n),
      fact priceSource "Der Schätzungswert zur Prüfung der gesetzlich bestimmten Obergrenze ist rechtlich geprüft" v.qualifiedAppraisedThreshold,
      match v.appraisedThreshold with
      | some upper => .check "Der bestimmte Übernahmepreis überschreitet den geprüften Schätzungswert nicht" (n ≤ upper)
      | none => gap priceSource "Der geeignete Schätzungswert als Obergrenze ist festgestellt"]
  | .unknown => gap priceSource "Eine gegebenenfalls abweichende bezifferte Anordnung ist geprüft"
  | .disputed => fact priceSource "Der Inhalt einer abweichenden bezifferten Erblasseranordnung ist streitig" .disputed
  | _ => .bottom

inductive AcquisitionBasis where
  | multipleExpress (instruction : Instruction) (grantsRightToTakeOverThisFarm : Evidence)
  | multiplePresumption (evidence : FarmTakeover)
  | soleHeir (instruction : Instruction) (singleHeirAtDeath : Evidence)
  | unknown | disputed
  deriving Repr

structure Case where
  claimant : EligibleClaimant
  farm : FarmKey
  acquirer : EligibleClaimant
  appraisal : FarmAppraisal
  acquisition : Occurrence
  inheritedLandgutInThisEstate : Evidence := .unknown
  exactlyThisFarmAcquiredFromEstate : Evidence := .unknown
  positionAsCoheirAtTaking : Evidence := .unknown
  basis : AcquisitionBasis := .unknown
  deriving Repr

def Case.protectedAcquirer (c : Case) : Guard := .all [
  c.claimant.estate.death,
  .check "Bewertungspflichtteil, Grundstückserwerber und Landgut gehören zum genau bezeichneten Nachlass"
    (c.farm.estate == estateKey c.claimant.estate && c.farm.estate == estateKey c.acquirer.estate &&
      c.farm.inheritor == c.acquirer.beneficiary.id && !c.farm.farm.isEmpty),
  c.acquirer.role,c.acquirer.beneficiary.capable c.acquirer.estate]

def Case.acquired (c : Case) : Guard :=
  .all [c.protectedAcquirer,c.appraisal.bound c.farm,
    .check "Rechtserwerb des Landguts ist als Ereignis seit dem Erbfall bezeichnet"
      (!c.acquisition.name.isEmpty && c.farm.estate.fallAt ≤ c.acquisition.atTime),
    c.acquisition.observed c.farm.estate.asOf "Das konkret bezeichnete Landgut wurde tatsächlich erworben" [jointSource],
    fact jointSource "Der bezeichnete Gegenstand ist als Landgut Teil dieses Nachlasses" c.inheritedLandgutInThisEstate,
    fact jointSource "Der konkrete Erwerber hat das bezeichnete Landgut im geprüften rechtlichen Umfang aus dem Nachlass übernommen"
      c.exactlyThisFarmAcquiredFromEstate]

def Case.presumptionSupports (c : Case) (q : FarmTakeover) : Guard :=
  let f := q.matter.context
  let g := c.farm.estate
  let atAcquisition : FarmTakeover := {q with matter.community.context.asOf := c.acquisition.atTime}
  let membership := q.matter.community.memberAt c.farm.inheritor c.acquisition.atTime [jointSource]
  .all [if c.positionAsCoheirAtTaking == .yes && membership.established false then
      fact jointSource "Die konkrete Zugehörigkeit zur Erbengemeinschaft bei Übernahme ist in beiden zugeordneten Akten ausdrücklich gegensätzlich beurteilt" .disputed
    else atAcquisition.inDoubt,
    .check "Der tatsächlich geprüfte §2049-Zweifelsfall gehört zum exakt bezeichneten Landgut, Erwerber und Erbfall"
      (q.farm == c.farm.farm && q.beneficiary == c.farm.inheritor && f.id == g.caseId && f.estate == g.estate &&
        f.decedent == g.decedent && f.fallAt == g.fallAt && f.asOf == g.asOf),
    .check "Der für den Pflichtteil gewählte Ertragswert ist genau der aus §2049 geprüfte Wert"
      (q.appraisedEarningsValue == some c.appraisal.earningsValue &&
        q.sustainableNetUnderPriorUse == c.appraisal.annualSustainableIncome),
    fact jointSource "Die Auswertung beruht auf einem bezifferten nachhaltigen Reinertrag bei ordnungsmäßiger bisheriger Nutzung"
      (if q.sustainableNetUnderPriorUse.isSome then q.orderlyOperationAndSustainableNetVerified else .unknown),
    fact jointSource "Gerade dieser sachlich geprüfte Ertragswert folgt aus dem qualifizierten nachhaltigen Ertrag"
      q.appraisalBasedOnQualifiedSustainableNet]

def Case.usesOrdinaryFarmValue (c : Case) : Guard := .all [c.acquired,
  fact jointSource "Der Erwerber hat das konkret bezeichnete Übernahmerecht als einer von mehreren Erben ausgeübt"
    c.positionAsCoheirAtTaking,
  match c.basis with
  | .multipleExpress (.earns document e) granted => .all [(.earns document e : Instruction).bound jointSource,
      fact jointSource "Der Erblasser hat dem konkreten übernehmenden Miterben dieses Übernahmerecht eingeräumt" granted]
  | .multiplePresumption exact => c.presumptionSupports exact
  | .multipleExpress .. | .soleHeir .. => .bottom
  | .unknown => gap jointSource "Die Zuweisung des Ertragswert-Übernahmerechts ist festgestellt"
  | .disputed => fact jointSource "Die Rechtsgrundlage des Übernahmerechts ist streitig" .disputed]

def Case.usesSpecifiedMultipleHeirPrice (c : Case) : Guard := .all [c.acquired,
  fact priceSource "Der Erwerber hat das konkrete Übernahmerecht als einer von mehreren Erben ausgeübt"
    c.positionAsCoheirAtTaking,
  match c.basis with
  | .multipleExpress term granted => .all [
      fact priceSource "Das konkrete übernommene Recht beruht auf der bezeichneten Verfügung" granted,
      term.withinLimits c.appraisal]
  | .unknown => gap priceSource "Der ausdrücklich bestimmte andere Übernahmepreis ist zugeordnet"
  | .disputed => fact priceSource "Die Grundlage eines anderen Übernahmepreises ist streitig" .disputed
  | _ => .bottom]

def Case.usesSoleValuation (c : Case) : Guard := .all [c.acquired,
  match c.basis with
  | .soleHeir term sole => .all [
      if sole == .yes && c.positionAsCoheirAtTaking == .yes then
        fact soleSource "Derselbe Erwerber ist widersprüchlich als Alleinerbe und als Miterbe ausgewiesen" .disputed
      else fact soleSource "Der bezeichnete Erwerber ist der einzige Erbe" sole,
      match term with
      | .different .. => term.withinLimits c.appraisal
      | _ => term.bound soleSource]
  | .unknown => gap soleSource "Eine gegebenenfalls wirksame Anordnung im Alleinerbenfall ist geprüft"
  | .disputed => fact soleSource "Die mögliche Alleinerbenstellung oder zugehörige Wertanordnung ist streitig" .disputed
  | _ => .bottom]

def Case.value (c : Case) : Option Nat :=
  if c.usesOrdinaryFarmValue.established then some c.appraisal.earningsValue
  else
    match c.basis with
    | .multipleExpress term _ => if c.usesSpecifiedMultipleHeirPrice.established then term.price c.appraisal else none
    | .soleHeir term _ => if c.usesSoleValuation.established then term.price c.appraisal else none
    | _ => none

def Case.forAssessment (c : Case) (position : ValuedPosition) : Option ValuedPosition := do
  let amount ← c.value
  if position.estate == c.farm.estate && position.position == c.farm.farm &&
      position.forFallAt == c.farm.estate.fallAt && position.currency == c.appraisal.currency &&
      (position.bound c.claimant c.appraisal.currency).established then
    some {position with amount,method := .appraised .yes}
  else none

def Case.findings (c : Case) : List (Branch String) :=
  let subject := c.claimant.subject ++ " · " ++ c.farm.farm ++ " · " ++ c.farm.inheritor
  let t := some c.acquisition.atTime
  let computed := c.value
  [emit "2312-after-multiple-heirs-takeover-the-earnings-value-applies" subject
     (computed.elim "Der Ertragswert ist für den Pflichtteil im konkreten Fall der ausgeübten Übernahme angesetzt."
       (fun n => s!"Der angesetzte Ertragswert beträgt {n} kleinere Währungseinheiten ({c.appraisal.currency})."))
     jointSource c.usesOrdinaryFarmValue t,
   emit "2312-the-specified-other-price-is-within-the-allowed-bounds" subject
     (computed.elim "Der zugelassene Übernahmepreis liegt zwischen Ertragswert und Schätzungswert."
       (fun n => s!"Der ausdrücklich bestimmte Übernahmepreis beträgt {n} kleinere Währungseinheiten ({c.appraisal.currency})."))
     priceSource c.usesSpecifiedMultipleHeirPrice t,
   emit "2312-testator-determined-the-farm-value-in-the-sole-heir-case" subject
     (computed.elim "Die konkret wirksame Anordnung zum Wert der Alleinerbschaft ist für die Pflichtteilsbewertung angesetzt."
       (fun n => s!"Der Wert des Landguts bei Alleinerbschaft beträgt {n} kleinere Währungseinheiten ({c.appraisal.currency})."))
     soleSource c.usesSoleValuation t,
   emit "2312-identified-farm-acquirer-is-within-a-protected-class-under-2303" subject
     "Der konkret bezeichnete Erwerber gehört zum persönlichen Kreis der in § 2303 erfassten Personen."
     protectedSource c.protectedAcquirer t]

namespace Examples

open CompulsoryShareBasics.Examples (anna probate living)

private def acquirer : EligibleClaimant := {anna with beneficiary := living "Bruno Alt"}
private def key : FarmKey := ⟨estateKey probate,"Landgut L82",acquirer.beneficiary.id⟩
private def appraised : FarmAppraisal := ⟨key,probate.fallAt,"EUR",some 1400000,19000000,some 27000000,.yes,.yes⟩
private def estate : EstateInterimAdministration.Estate := ⟨probate.id,"Konkreter Landgutnachlass",probate.decedent,
  probate.estate,probate.fallAt,probate.asOf,.yes,.yes⟩
private def member (name : String) : EstateCommunity.Member := ⟨name,.yes,probate.fallAt,probate.asOf,.yes,.no,some ⟨1,2⟩,.yes⟩
private def matter : EstatePartition.Matter := ⟨⟨estate,[member acquirer.beneficiary.id,member anna.beneficiary.id],.yes,.yes,
  .undividedThrough probate.asOf .yes⟩,.asset key.farm,acquirer.beneficiary.id,.yes,.yes⟩
private def takeover : FarmTakeover := ⟨matter,key.farm,key.inheritor,.yes,.yes,.genuineDoubt,some 1400000,.yes,some 19000000,.yes⟩
private def through2049 : Case := ⟨anna,key,acquirer,appraised,⟨"Ausgeübte Übernahme am Stichtag E93",290,.yes⟩,
  .yes,.yes,.yes,.multiplePresumption takeover⟩
private def explicit (amount : Nat) : Case := {
  through2049 with basis := .multipleExpress (.different "Übernahmepreisanordnung im Testament T61" amount .yes) .yes }
private def sole : Case := {
  through2049 with
  positionAsCoheirAtTaking := .no
  basis := .soleHeir (.different "Pflichtteilswertanordnung im Testament K51" 22000000 .yes) .yes }
private def outsider : Case := {through2049 with acquirer.relation := .other}
private def laterCommunityMember : FarmTakeover := {
  takeover with
  matter.community.members := [{member acquirer.beneficiary.id with fromTime := 365},member anna.beneficiary.id] }
private def originalValuation : ValuedPosition := ⟨key.estate,key.farm,probate.fallAt,"EUR",27000000,.yes,.appraised .yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 38000000
set_option maxRecDepth 18000

theorem the_actual_2049_presumption_requires_exercise_the_specific_farm_and_an_acquirer_in_the_protected_class :
    through2049.usesOrdinaryFarmValue.established && through2049.value = some 19000000 &&
    (through2049.forAssessment originalValuation).map ValuedPosition.amount = some 19000000 &&
    (through2049.forAssessment {originalValuation with position := "Unabhängige Hofstelle"}).isNone &&
    ({through2049 with exactlyThisFarmAcquiredFromEstate := .no}.usesOrdinaryFarmValue).established false &&
    ({through2049 with basis := .multiplePresumption laterCommunityMember}.usesOrdinaryFarmValue).gaps.any
      (fun p => p.evidence == Evidence.disputed) &&
    ({through2049 with basis := .multiplePresumption {takeover with intent := .unknown}}.usesOrdinaryFarmValue).established = false &&
    outsider.protectedAcquirer.established false := by decide

theorem the_specified_price_has_inclusive_proven_bounds_and_the_sole_heir_path_needs_its_own_instruction :
    (explicit 19000000).value = some 19000000 &&
    (explicit 27000000).value = some 27000000 &&
    (explicit 18000000).usesSpecifiedMultipleHeirPrice.established false &&
    (explicit 27000001).usesSpecifiedMultipleHeirPrice.established false &&
    openGuard ({explicit 22000000 with appraisal.qualifiedAppraisedThreshold := .unknown}.usesSpecifiedMultipleHeirPrice) &&
    sole.usesSoleValuation.established && sole.value = some 22000000 &&
    openGuard ({sole with positionAsCoheirAtTaking := .yes}.usesSoleValuation) &&
    openGuard ({sole with basis := .soleHeir .unknown .yes}.usesSoleValuation) := by decide

private def row (id description : String) (c : Case) : PackageCase :=
  ⟨"CPF-" ++ id,description,c.findings,some probate.asOf,[],
    ["Die Werte sind vermögensbezogene, zum Erbfall fachlich bestimmte Ansätze in kleiner Währungseinheit."]⟩

def cases : List PackageCase := [
  row "EARNINGS-VALUE-AFTER-TAKEOVER" "Der übernehmende Miterbe hat das Landgut tatsächlich übernommen. Der gesetzlich bestimmte Zweifelsfall nach § 2049 und der daran gebundene Ertragswert sind belegt."
    through2049,
  row "PRESUMPTION-UNRESOLVED" "Ob die zunächst unvollständige Auslegung ein rechtlich beachtlicher Zweifelsfall ist, bleibt offen."
    {through2049 with basis := .multiplePresumption {takeover with intent := .unknown}},
  row "TAKEOVER-NEVER-EXERCISED" "Das geprüfte Recht ist eingeräumt, die konkret behauptete Übernahme fand ausdrücklich nicht statt."
    {through2049 with exactlyThisFarmAcquiredFromEstate := .no},
  row "OTHER-PRICE-AT-UPPER-LIMIT" "Der durch Verfügung bestimmte Übernahmepreis liegt genau auf der zulässigen Obergrenze des Schätzungswerts."
    (explicit 27000000),
  row "OTHER-PRICE-ABOVE-UPPER-LIMIT" "Der ausdrücklich bestimmte Preis überschreitet den Schätzungswert."
    (explicit 27000001),
  row "SOLE-HEIR-INSTRUCTION" "Ein einziger Erbe erwirbt das Landgut. Eine ausdrückliche Anordnung bestimmt einen Wert innerhalb der genannten gesetzlichen Grenzen."
    sole,
  row "SOLE-HEIR-WITHOUT-VERIFIED-INSTRUCTION" "Der Erwerb durch den Alleinerben ist belegt. Für die konkrete Pflichtteilsbewertung ist die Erblasseranordnung ungeklärt."
    {sole with basis := .soleHeir .unknown .yes},
  row "ACQUIRER-NOT-IN-THE-PROTECTED-CLASS" "Der konkrete übernehmende Erbe steht in keiner für § 2303 maßgeblichen Familienrolle."
    outsider]

end Examples

def package : Package := ⟨"compulsory-share-farm-valuation",
  "Wert eines übernommenen Landguts für den Pflichtteil nach § 2312 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareFarmValuation
