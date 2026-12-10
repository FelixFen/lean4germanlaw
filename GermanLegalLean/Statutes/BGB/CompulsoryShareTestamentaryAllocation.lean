import GermanLegalLean.Statutes.BGB.CompulsoryShareTestamentaryBurden
import GermanLegalLean.Statutes.BGB.CompulsoryShareLegacyDisclaimerBurden
import GermanLegalLean.Statutes.BGB.UnilateralInheritanceContractDispositions

namespace GermanLegalLean.BGB.CompulsoryShareTestamentaryAllocation

open Std.Internal (Rat)
open CompulsoryShareBasics (LiableHeir fact gap emit)
open CompulsoryShareTestamentaryBurden (Load AllocatedLoad Account)
open CompulsoryShareLegacyDisclaimerBurden (Participant)
open ClaimReleaseAndAssignment (ClaimRef)
open TestamentaryLegacyAllocation (ScopeKey)

abbrev distributionSource := "bgb.2324.1.testator-may-assign-particular-compulsory-load-internally-to-heirs"
abbrev modificationSource := "bgb.2324.1.testator-may-vary-only-the-stated-compulsory-burden-provisions"

inductive Target where
  | ordinaryLegacyOrChargeReduction (burden : ScopeKey)
  | heirSubstitution (assignment : String)
  | legacyDisclaimer (legacy : TestamentaryLegacyElection.ElectionKey)
  | secondaryBurden (secondary : ScopeKey)
  | excludedOrdinaryRefusal (burden : ScopeKey)
  | legateeMinimum | heirMinimum | postDivisionDefence | externalClaim | other
  deriving BEq, Repr

def Target.covered : Target → Bool
  | .ordinaryLegacyOrChargeReduction _ | .heirSubstitution _ | .legacyDisclaimer _
  | .secondaryBurden _ | .excludedOrdinaryRefusal _ => true
  | _ => false

def Target.label : Target → String
  | .ordinaryLegacyOrChargeReduction k => "§ 2318 Abs. 1 · " ++ k.will ++ " · " ++ k.clause ++ " · " ++ k.extent
  | .heirSubstitution assignment => "§ 2320 · " ++ assignment
  | .legacyDisclaimer key => "§ 2321 · " ++ key.scope.clause ++ " · " ++ key.scope.extent
  | .secondaryBurden k => "§ 2322 · " ++ k.will ++ " · " ++ k.clause ++ " · " ++ k.extent
  | .excludedOrdinaryRefusal k => "§ 2323 · " ++ k.will ++ " · " ++ k.clause ++ " · " ++ k.extent
  | .legateeMinimum => "§ 2318 Abs. 2"
  | .heirMinimum => "§ 2318 Abs. 3"
  | .postDivisionDefence => "§ 2319"
  | .externalClaim => "Forderung des Pflichtteilsgläubigers"
  | .other => "Anderer Regelungsbereich"

private def scopeInEstate (k : ScopeKey) (b : Load) : Bool :=
  k.caseId == b.right.claimant.estate.id && k.estate == b.right.claimant.estate.estate &&
    k.testator == b.right.claimant.estate.decedent && k.fall == b.right.opening.atTime &&
    !k.will.isEmpty && !k.clause.isEmpty && !k.benefit.isEmpty && !k.extent.isEmpty

def Target.inEstate (t : Target) (l : Load) : Guard := .all [
  .check "Die bezeichnete Norm gehört zum ausdrücklich erfassten Regelungsbereich"
    t.covered,
  match t with
  | .ordinaryLegacyOrChargeReduction k | .secondaryBurden k | .excludedOrdinaryRefusal k =>
    .check "Vermächtnis oder Auflage gehört zum selben Erbfall und konkret erfassten Ausschnitt" (scopeInEstate k l)
  | .legacyDisclaimer k => .check "Vermächtnisausschlagung betrifft diese pflichtteilsberechtigte Person und denselben Erbfall"
      (scopeInEstate k.scope l && k.original == l.right.identity.originalCreditor)
  | .heirSubstitution label => .check "Die vom Erblasser beabsichtigte Erwerbssituation ist eindeutig bezeichnet" !label.isEmpty
  | _ => .bottom]

inductive Instrument where
  | testament (w : TestamentaryDesignations.Will) (clause : String)
  | unilateralInInheritanceContract (existing : UnilateralInheritanceContractDispositions.UnilateralClause)

def Instrument.will : Instrument → TestamentaryDesignations.Will
  | .testament w _ => w
  | .unilateralInInheritanceContract u => u.asTestamentaryInstrument

def Instrument.clause : Instrument → String
  | .testament _ c => c
  | .unilateralInInheritanceContract u => u.clause.clause

def Instrument.binds (w : Instrument) (b : Load) (source : String) : Guard :=
  let actual := w.will
  .all [actual.guard [source],
    .check "Urkunde und konkrete Klausel gehören zur Rechtsnachfolge desselben Erblassers"
      (actual.review.caseId == b.right.claimant.estate.id && actual.review.asOf == b.right.claimant.estate.asOf &&
        actual.testator == b.right.claimant.estate.decedent && !w.clause.isEmpty),
    match actual.executed.time with
    | some t => if t == b.right.opening.atTime then
        gap source "Reihenfolge der Errichtung und des Todes bei geteilter Zeitmarke ist rechtlich festgestellt"
      else .check "Die konkrete Verfügung wurde vor dem Erbfall errichtet" (t < b.right.opening.atTime)
    | none => gap source "Die Errichtung der konkret zugeordneten Verfügung ist datiert",
    match w with
    | .testament .. => .top
    | .unilateralInInheritanceContract u => u.permitted]

structure Directive where
  instrument : Instrument
  affectedClaim : ClaimRef
  account : Account
  lawfullyOperativeInThisPreciseScope : Evidence := .unknown

def Directive.applies (d : Directive) (b : Load) (src : String) : Guard := .all [b.bound src,d.instrument.binds b src,
  .check "Verfügung betrifft dieselbe konkret identifizierte Erbenlast und denselben Bewertungsstand"
    (d.affectedClaim == b.right.identity && d.account == b.account),
  fact src "Genau diese wirksame Anordnung ist nach Inhalt, Adressaten und Umfang ausgelegt sowie im geprüften Ausschnitt fortgeltend"
    d.lawfullyOperativeInThisPreciseScope]

structure Assignment where
  directive : Directive
  chargedHeir : LiableHeir
  otherHeir : LiableHeir
  assignedAmount : Rat
  amountAndExclusiveAllocationForThesePartiesEstablished : Evidence := .unknown

def Assignment.internallyAssigns (a : Assignment) (b : Load) : Guard := .all [a.directive.applies b distributionSource,
  a.chargedHeir.isOtherHeir b.right.claimant distributionSource,a.otherHeir.isOtherHeir b.right.claimant distributionSource,
  .check "Die interne Last wird zwischen zwei genau dafür erfassten, verschiedenen Erben angeordnet"
    (a.chargedHeir.person != a.otherHeir.person),
  .check "Der genau zugewiesene Anteil besteht in derselben Forderung und reicht nicht über die konkrete Last hinaus"
    (0 ≤ a.assignedAmount && a.assignedAmount ≤ b.balance.value),
  fact distributionSource "Die wirksame Klausel legt der bezeichneten Erbenpartei genau diesen intern abgegrenzten Betrag auf"
    a.amountAndExclusiveAllocationForThesePartiesEstablished]

def Assignment.toAllocation (a : Assignment) (b : Load) : Option AllocatedLoad :=
  if (a.internallyAssigns b).established then some ⟨b.account,b.right.identity,a.chargedHeir.person,a.assignedAmount,.yes⟩
  else none

inductive Replacement where
  | internalAmount (amount : Rat)
  | noOrdinaryWithholding
  | differentReductionCap (amount : Rat)
  | unknown | disputed
  deriving Repr

def Replacement.suitable (e : Replacement) (t : Target) (b : Load) : Guard :=
  match e,t with
  | .internalAmount v,.heirSubstitution _ | .internalAmount v,.legacyDisclaimer _ =>
    .check "Die bestätigte Betragszuweisung reicht nur bis zur Höhe der konkret erfassten Pflichtteilslast" (0 ≤ v && v ≤ b.balance.value)
  | .noOrdinaryWithholding,.ordinaryLegacyOrChargeReduction _ | .noOrdinaryWithholding,.secondaryBurden _ |
    .noOrdinaryWithholding,.excludedOrdinaryRefusal _ => .top
  | .differentReductionCap v,.ordinaryLegacyOrChargeReduction _ | .differentReductionCap v,.secondaryBurden _ |
    .differentReductionCap v,.excludedOrdinaryRefusal _ =>
    .check "Die konkret angeordnete Kürzungsgrenze ist beziffert und überschreitet nicht die geprüfte Pflichtteilslast" (0 ≤ v && v ≤ b.balance.value)
  | .unknown,_ => gap modificationSource "Der an die Stelle der gesetzlichen Rechtsfolge tretende konkrete Inhalt ist festgestellt"
  | .disputed,_ => fact modificationSource "Die konkret beabsichtigte abweichende Rechtsfolge ist streitig" .disputed
  | _,_ => .bottom

def Replacement.describe (e : Replacement) (currency : String) : String := match e with
  | .internalAmount v => s!"Die intern zu tragende Last beträgt {v} kleinere Währungseinheiten ({currency})."
  | .noOrdinaryWithholding => "Im genannten Umfang besteht wegen dieser Last keine gewöhnliche Leistungsverweigerung."
  | .differentReductionCap v => s!"Die konkret angeordnete Kürzungsgrenze beträgt {v} kleinere Währungseinheiten ({currency})."
  | .unknown | .disputed => "Der maßgebliche Inhalt der abweichenden Anordnung ist offen."

structure Variation where
  directive : Directive
  first : Participant
  second : Participant
  intendedTarget : Target
  replacement : Replacement
  actuallyVariesExactlyThisDefault : Evidence := .unknown

private def Participant.matchesBenefit (p : Participant) (k : ScopeKey) : Bool := match p with
  | .heir _ => true
  | .legatee l _ _ => l.scope.key == k

def Variation.partiesCover (v : Variation) (tested : Target) : Guard :=
  match tested with
  | .ordinaryLegacyOrChargeReduction k | .secondaryBurden k | .excludedOrdinaryRefusal k =>
    .check "Ein als Vermächtnisnehmer an der abweichenden Zuordnung Beteiligter erhält genau die betroffene Zuwendung"
      (Participant.matchesBenefit v.first k && Participant.matchesBenefit v.second k)
  | _ => .top

def Variation.displaces (v : Variation) (b : Load) (tested : Target) : Guard := .all [
  v.directive.applies b modificationSource,tested.inEstate b,v.first.qualified b,v.second.qualified b,
  v.partiesCover tested,
  .check "Die geprüfte Abweichung erfasst eine Innenbeziehung zwischen zwei verschiedenen rechtlich beteiligten Personen"
    (v.first.person != v.second.person),
  .check "Geprüft wird die ausdrücklich in dieser konkreten Klausel abweichend behandelte Rechtsfrage und testamentarische Position"
    (v.intendedTarget == tested),
  v.replacement.suitable tested b,
  fact modificationSource "Die rechtlich ausgelegte Verfügung verändert gerade die bezeichnete gesetzliche Rechtsfolge im konkreten Innenverhältnis"
    v.actuallyVariesExactlyThisDefault]

def Variation.matchesActualParties (v : Variation) (r : CompulsoryShareTestamentaryBurden.Review) : Bool :=
  let heir := r.subject.bearer
  let holders := v.first.person == heir || v.second.person == heir
  match r.subject with
  | .legacy _ recipient _ => holders && (v.first.person == recipient || v.second.person == recipient)
  | .charge _ => holders

def Variation.ordinaryReduction (v : Variation) (r : CompulsoryShareTestamentaryBurden.Review) : Option Rat :=
  if (v.displaces r.load (.ordinaryLegacyOrChargeReduction r.subject.scope.key)).established &&
      r.common.established && r.legateeLimit.established &&
      v.matchesActualParties r then
    match v.replacement with
    | .noOrdinaryWithholding => some 0
    | .differentReductionCap amount =>
      let limit := r.maximumAfterRecipientFloor
      some (if amount ≤ limit then amount else limit)
    | _ => none
  else none

def Assignment.finding (a : Assignment) (b : Load) : Branch String :=
  emit "2324-testator-can-allocate-the-exact-compulsory-load-to-this-heir-internally"
    (a.directive.instrument.will.id ++ " · " ++ a.directive.instrument.clause ++ " · " ++ a.chargedHeir.person)
    s!"Die konkret zugeordnete Verfügung weist {a.assignedAmount} kleinere Währungseinheiten ({b.account.currency}) der Pflichtteilslast im Verhältnis zu {a.otherHeir.person} zu."
    distributionSource (a.internallyAssigns b) (some b.account.measuredAt)

def Variation.finding (v : Variation) (b : Load) (tested : Target) : Branch String :=
  emit "2324-specific-testamentary-variation-displaces-the-enumerated-default-in-its-scope"
    (v.directive.instrument.will.id ++ " · " ++ v.directive.instrument.clause ++ " · " ++ tested.label ++ " · " ++
      v.first.person ++ " / " ++ v.second.person ++ " · " ++ b.right.identity.id)
    (v.replacement.describe b.account.currency)
    modificationSource (v.displaces b tested) (some b.account.measuredAt)

def Variation.reductionFinding (v : Variation) (r : CompulsoryShareTestamentaryBurden.Review) : Branch String :=
  let b := r.load
  let derived := v.ordinaryReduction r
  emit "2324-confirmed-variation-changes-the-ordinary-computed-limit"
    (r.subject.bearer ++ " · " ++ r.subject.valueHolder ++ " · " ++ r.subject.scope.subject ++ " · " ++ b.right.identity.id)
    (match derived,r.regularReduction with
     | some newLimit,some defaultLimit =>
       s!"Die konkret abweichende Kürzungsgrenze beträgt {newLimit}. Nach der gewöhnlichen Regel wären es {defaultLimit} kleinere Währungseinheiten ({b.account.currency})."
     | some newLimit,none => s!"Die konkret abweichende Kürzungsgrenze beträgt {newLimit} kleinere Währungseinheiten ({b.account.currency})."
     | none,_ => "Die tatsächliche konkrete Kürzungsgrenze aufgrund dieser Anordnung ist geprüft.")
    modificationSource (.all [v.displaces b (.ordinaryLegacyOrChargeReduction r.subject.scope.key),r.common,r.legateeLimit,
      .check "Die Verfügung löst die ermittelte Kürzungsfrage zwischen dem tatsächlichen Beschwerten und Begünstigten"
        (v.matchesActualParties r),
      if derived.isSome then .top else gap modificationSource "Die geklärte abweichende Kürzungsgrenze ist beziffert"])
    (some b.account.measuredAt)

namespace Examples

open CompulsoryShareBasics (estateKey)
open CompulsoryShareBasics.Examples (heir probate)
open CompulsoryShareTestamentaryBurden.Examples (account appraise basis load)
open GermanLegalLean.Examples.CompulsoryShareBurdenElectionFixtures (legatee)

private def otherHeir : LiableHeir := ⟨estateKey probate,"Dora Alt",.yes⟩
private def actualWill := legatee.grant.legacy.scope.gift.will
private def directive : Directive :=
  ⟨.testament actualWill "Interne Pflichtteilslast D91",basis.identity,account,.yes⟩
private def assignment : Assignment := ⟨directive,heir,otherHeir,175000,.yes⟩
private def first := Participant.heir heir
private def second := Participant.legatee legatee.grant.legacy "Nils Alt" .yes
private def unrelated := Participant.legatee
  {legatee.grant.legacy with scope.gift.clause := "Andere Zuwendung"} "Nils Alt" .yes
private def unrelatedLegatee := Participant.legatee legatee.grant.legacy "Anton Alt" .yes
private def benefit := legatee.grant.key.scope
private def provision : Target := .ordinaryLegacyOrChargeReduction benefit
private def variation : Variation := ⟨directive,first,second,provision,.differentReductionCap 20000,.yes⟩
private def successor : Target := .heirSubstitution "Beates testamentarisch bestimmter Erbteil U6"
private def redirection : Variation := ⟨directive,first,.heir otherHeir,successor,.internalAmount 125000,.yes⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def ongoing : CompulsoryShareTestamentaryBurden.Review := ⟨load,
  .legacy ⟨legatee.grant.legacy,heir.person,⟨benefit,heir.person,.heir,400,.yes⟩,
    .noOtherInstruction ⟨benefit,"Keine andere Beschwer für dieses Vermächtnis",.yes⟩⟩ "Nils Alt" .yes,
  ⟨account,basis.identity,heir.person,300000,.yes⟩,
  appraise "Verbleibender Erbteil vor Pflichtteilslast" heir.person 800000,
  appraise legatee.grant.legacy.scope.subject "Nils Alt" 200000,[],.yes,.ordinary .yes,none,.unknown⟩

set_option maxHeartbeats 37000000
set_option maxRecDepth 14000

theorem the_actual_will_translates_to_an_exact_allocation_between_the_two_identified_heirs :
    (assignment.internallyAssigns load).established &&
    (assignment.toAllocation load).map (·.amount) == some 175000 &&
    ({assignment with assignedAmount := 450000}.internallyAssigns load).established false &&
    ({assignment with otherHeir := heir}.internallyAssigns load).established false &&
    ({assignment with directive.affectedClaim.id := "Fremde Anspruchsakte"}.internallyAssigns load).established false := by decide

theorem only_the_precise_covered_rule_and_bound_relationship_get_the_specified_variation :
    (variation.displaces load provision).established &&
    (redirection.displaces load successor).established &&
    (variation.displaces load (.ordinaryLegacyOrChargeReduction {benefit with extent := "Fremder Gegenstandsausschnitt"})).established false &&
    ({variation with intendedTarget := .legateeMinimum}.displaces load .legateeMinimum).established false &&
    ({variation with intendedTarget := .heirMinimum}.displaces load .heirMinimum).established false &&
    ({variation with intendedTarget := .postDivisionDefence}.displaces load .postDivisionDefence).established false &&
    ({variation with intendedTarget := .externalClaim}.displaces load .externalClaim).established false &&
    openGuard ({variation with directive.lawfullyOperativeInThisPreciseScope := .unknown}.displaces load provision) := by decide

theorem the_displaced_ordinary_rule_has_a_different_executable_limit_and_still_checks_the_specific_legatee :
    ongoing.regularReduction == some 60000 && variation.ordinaryReduction ongoing == some 20000 &&
    ({variation with replacement := .noOrdinaryWithholding}.ordinaryReduction ongoing) == some 0 &&
    (variation.ordinaryReduction {ongoing with protection := .unknown}).isNone &&
    ({variation with second := unrelated}.ordinaryReduction ongoing).isNone &&
    ({variation with second := unrelatedLegatee}.ordinaryReduction ongoing).isNone := by decide

private def row (id description : String) (outcomes : List (Branch String)) : PackageCase :=
  ⟨"CPTA-" ++ id,description,outcomes,some 400,[],
    ["Die Auswertung behandelt nur den bezeichneten Inhalt der erbrechtlichen Verfügung im konkreten Innenverhältnis."]⟩

def cases : List PackageCase := [
  row "EXACT-TESTAMENTARY-SHARE-AMONG-HEIRS" "Das Testament weist einen bestimmten Teil von 175000 Cent aus der belegten Pflichtteilslast ausdrücklich Beate im Verhältnis zu Dora zu."
    [assignment.finding load],
  row "CANNOT-ASSIGN-A-LARGER-PART-OF-THE-SAME-LOAD" "Die konkrete Zuordnung von 450000 Cent soll dieselbe nur 300000 Cent betragende Pflichtteilslast betreffen."
    [({assignment with assignedAmount := 450000}.finding load)],
  row "SPECIFIC-ORDINARY-REDUCTION-CAP" "Das Testament ordnet für den genau bezeichneten Vermächtnisausschnitt bei Nils eine abweichende Kürzungsgrenze von 20000 Cent an."
    [variation.finding load provision,variation.reductionFinding ongoing],
  row "SAME-SCOPE-BUT-WRONG-RECIPIENT" "Die Verfügung erfasst eine Innenbeziehung mit Anton; die konkrete gerichtete Vermächtnisleistung ist jedoch Nils zugeordnet."
    [({variation with second := unrelatedLegatee}.reductionFinding ongoing)],
  row "MODIFIES-THE-IDENTIFIED-HEIR-SUBSTITUTION" "Die wirksame Verfügung ordnet innerhalb des konkret bestimmten Erbteils anstelle des gesetzlichen Regelfalls einen Betrag von 125000 Cent zu."
    [redirection.finding load successor],
  row "SIMILAR-CLAUSE-DIFFERENT-SCOPE" "Dieselbe Vertrags- oder Testamentsklausel wird für einen anderen rechtlich getrennten Leistungsumfang auf dieselbe Art der Kürzung angewandt."
    [variation.finding load (.ordinaryLegacyOrChargeReduction {benefit with extent := "Fremder Gegenstandsausschnitt"})],
  row "THIRD-PARTY-CLAIM-OUTSIDE-THIS-POWER" "Eine interne Verfügung soll unmittelbar den Umfang des Pflichtteilsanspruchs des externen Gläubigers bestimmen."
    [({variation with intendedTarget := .externalClaim}.finding load .externalClaim)],
  row "INDEPENDENT-MINIMA-OUTSIDE-THIS-POWER" "Dieselbe erbrechtliche Verfügung wird zur Abweichung von eigenen Mindestpflichtteilen oder der gesonderten Einrede nach der Teilung angeführt."
    [({variation with intendedTarget := .legateeMinimum}.finding load .legateeMinimum),
     ({variation with intendedTarget := .heirMinimum}.finding load .heirMinimum),
     ({variation with intendedTarget := .postDivisionDefence}.finding load .postDivisionDefence)],
  row "CLAUSE-EFFECT-OPEN" "Die testamentarisch behauptete Regel ist bezeichnet. Entscheidend bleibt die noch offene rechtliche Feststellung, ob sie im gerade geprüften Umfang wirksam ist."
    [({variation with directive.lawfullyOperativeInThisPreciseScope := .unknown}.finding load provision)]]

end Examples

def package : Package := ⟨"compulsory-share-testamentary-allocation",
  "Abweichende Lastenzuweisung durch Verfügung von Todes wegen nach § 2324 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareTestamentaryAllocation
