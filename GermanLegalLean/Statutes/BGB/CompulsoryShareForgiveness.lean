import GermanLegalLean.Statutes.BGB.CompulsoryShareDeprivation

namespace GermanLegalLean.BGB.CompulsoryShareForgiveness

open CompulsoryShareBasics (ClaimKey fact gap emit)
open CompulsoryShareDeprivation (Matter Ground strictlyBefore)
open PerformanceBreach (Occurrence)

abbrev powerSource := "bgb.2337.1.extinguishes-the-deprivation-power-for-forgiven-conduct"
abbrev orderSource := "bgb.2337.2.makes-the-testamentary-deprivation-order-ineffective"

structure Forgiveness where
  claim : ClaimKey
  conduct : String
  forgiver : String
  forgivee : String
  event : Occurrence
  legallyForgaveThisConduct : Evidence := .unknown
  deriving Repr

def Forgiveness.sameConduct (f : Forgiveness) (g : Ground) (m : Matter) : Bool :=
  f.claim == m.scope && f.conduct == g.conduct.event.name && f.forgiver == m.claimant.estate.decedent &&
    f.forgivee == g.conduct.actor

def Forgiveness.establishedFor (f : Forgiveness) (g : Ground) (m : Matter) (src : String) : Guard := .all [
  if f.sameConduct g m then .top
  else gap src "Die Verzeihung betrifft dieselbe Pflichtteilsposition, den Erblasser und gerade den konkreten Sachgrund",
  .check "Der Vorgang der rechtlich geprüften Verzeihung ist bezeichnet" !f.event.name.isEmpty,
  f.event.observed m.claimant.estate.asOf "Die konkret festgestellte Verzeihung" [src],
  strictlyBefore g.conduct.event f.event src "Die Verzeihung erfolgt nach dem konkret betroffenen Verhalten",
  strictlyBefore f.event m.opening src "Der Erblasser hat zu Lebzeiten verziehen",
  fact src "Der Erblasser hat dem Pflichtteilsberechtigten gerade dieses Verhalten rechtlich verziehen" f.legallyForgaveThisConduct]

structure NoForgiveness where
  claim : ClaimKey
  act : String
  throughOpening : String
  noEffectiveForgivenessOfThisGroundDuringTheInterval : Evidence := .unknown
  deriving Repr

def NoForgiveness.applies (f : NoForgiveness) (g : Ground) (m : Matter) : Guard :=
  if f.claim == m.scope && f.act == g.conduct.event.name && f.throughOpening == m.opening.name then
    fact orderSource "Die für diesen Sachgrund maßgebliche Fallakte schließt rechtliche Verzeihung bis zum Erbfall aus"
      f.noEffectiveForgivenessOfThisGroundDuringTheInterval
  else gap orderSource "Ausschluss der Verzeihung ist für diesen Grund und den Zeitraum bis genau diesem Erbfall festgestellt"

inductive Record where
  | forgiveness (f : Forgiveness)
  | noForgiveness (assessment : NoForgiveness)
  | unknown | disputed
  deriving Repr

structure Review where
  claimed : CompulsoryShareDeprivation.Review
  file : Record
  thisEntitlementExtentDependsOnlyOnTheTestedGround : Evidence := .unknown

def Review.forgivenessOfThisGround (r : Review) : Guard := .all [r.claimed.ground.initial r.claimed.matter,
  match r.file with
  | .forgiveness f => .all [f.establishedFor r.claimed.ground r.claimed.matter powerSource,
      if f.sameConduct r.claimed.ground r.claimed.matter && f.event.established == .yes &&
          r.claimed.disposition.executed.established == .yes && f.event.name == r.claimed.disposition.executed.name then
        fact powerSource "Der Errichtung und der tatsächlichen Verzeihung ist dieselbe Ereigniskennung zugeordnet" .disputed
      else .top,
      match r.claimed.proof with
      | some p =>
        if f.sameConduct r.claimed.ground r.claimed.matter && f.event.established == .yes &&
            (p.applies r.claimed.disposition r.claimed.matter r.claimed.ground.conduct.event.name).established &&
            p.asserted.name == f.event.name then
          fact powerSource "Die festgestellte Verzeihung und die spätere Geltendmachung derselben Klausel tragen widersprüchlich dieselbe Ereigniskennung" .disputed
        else .top
      | none => .top]
  | .noForgiveness proof => .deny (proof.applies r.claimed.ground r.claimed.matter)
  | .unknown => gap powerSource "Für genau diesen Entziehungsgrund ist mögliche Verzeihung beurteilt"
  | .disputed => fact powerSource "Verzeihung des konkreten Entziehungsgrunds ist streitig" .disputed]

def Review.extinguished (r : Review) : Guard := .all [r.claimed.ground.materiallyAvailable r.claimed.matter,
  r.forgivenessOfThisGround]

def Review.beforeDisposition (r : Review) : Guard :=
  let w := r.claimed.disposition
  .all [r.forgivenessOfThisGround,w.bound r.claimed.matter powerSource,
    match r.file with
    | .forgiveness f => strictlyBefore f.event w.executed powerSource "Der Erblasser hatte vor der späteren Errichtung bereits verziehen"
    | _ => gap powerSource "Zeitliche Reihenfolge von Verzeihung und konkret beabsichtigter Entziehung ist festgestellt"]

def Review.annulled (r : Review) : Guard :=
  let w := r.claimed.disposition
  .all [r.claimed.candidateAtOpening,r.forgivenessOfThisGround,
    fact orderSource "Der konkret betroffene dispositive Ausschnitt beruht rechtlich allein auf diesem Entziehungsgrund"
      r.thisEntitlementExtentDependsOnlyOnTheTestedGround,
    match r.file with
    | .forgiveness f => strictlyBefore w.executed f.event orderSource "Die Verzeihung liegt nach Errichtung der konkret zugeordneten Entziehungsklausel"
    | _ => gap orderSource "Reihenfolge der bereits angeordneten Entziehung und der Verzeihung steht fest"]

def Review.remainsOnProvenGround (r : Review) : Guard := .all [r.claimed.candidateAtOpening,r.claimed.reliesOnEstablishedGround,
  match r.file with
  | .noForgiveness f => f.applies r.claimed.ground r.claimed.matter
  | .forgiveness _ =>
    if r.forgivenessOfThisGround.established then .bottom
    else if r.forgivenessOfThisGround.gaps.any (·.evidence == .disputed) then
      fact orderSource "Die Verzeihung des geltend gemachten Grundes ist in der zugeordneten Akte streitig" .disputed
    else gap orderSource "Verzeihung des konkret angeführten Entziehungsgrundes ist bis zum Erbfall ausgeschlossen"
  | .unknown => gap orderSource "Wirksame Verzeihung ist für diesen nachgewiesenen Grund bis zum Erbfall ausgeschlossen"
  | .disputed => fact orderSource "Der Fortbestand dieses Entziehungsgrundes wegen streitiger Verzeihung ist ungeklärt" .disputed]

def Review.findings (r : Review) : List (Branch String) :=
  let w := r.claimed.disposition
  let affected := r.claimed.matter.subject ++ " · " ++ r.claimed.ground.conduct.event.name
  let subject := affected ++ " · " ++ w.document ++ " · " ++ w.clause ++ " · " ++ w.extent
  let forgiven := match r.file with | .forgiveness f => some f.event.atTime | _ => none
  [emit "2337-forgiven-conduct-no-longer-supports-a-deprivation-power" affected
    "Der Erblasser hat das bezeichnete Verhalten verziehen. Das konkret daran geknüpfte Recht zur Entziehung ist erloschen."
    powerSource r.extinguished forgiven,
   emit "2337-forgiveness-of-the-referenced-conduct-is-established" affected
    "Die Verzeihung des genau bezeichneten Verhaltens ist festgestellt."
    powerSource r.forgivenessOfThisGround forgiven,
   emit "2337-later-disposition-cannot-use-this-already-forgiven-ground" subject
    "Die spätere Anordnung kann im geprüften Umfang nicht auf den schon vorher verziehenen Entziehungsgrund gestützt werden."
    powerSource r.beforeDisposition (some w.executed.atTime),
   emit "2337-subsequent-forgiveness-invalidates-the-specified-deprivation-clause" subject
    "Die bezeichnete frühere Entziehungsklausel wird im geprüften, allein auf diesem Grund beruhenden Ausschnitt durch die Verzeihung unwirksam."
    orderSource r.annulled forgiven,
   emit "2337-otherwise-proved-ground-remains-after-the-forgiveness-check" subject
    "Die konkret nachgewiesene Grundlage trägt den geprüften Ausschnitt der Entziehung auch nach der Kontrolle auf Verzeihung."
    orderSource r.remainsOnProvenGround (some r.claimed.matter.opening.atTime)]

namespace Examples

open CompulsoryShareDeprivation.Examples (reviewed)

private def conduct := reviewed.ground.conduct.event.name
private def forgiven : Forgiveness := ⟨reviewed.matter.scope,conduct,reviewed.disposition.testator,
  reviewed.ground.conduct.actor,⟨"Festgestellte Verzeihung V21",131,.yes⟩,.yes⟩
private def later : Review := ⟨reviewed,.forgiveness forgiven,.yes⟩
private def earlier : Review := {later with file := .forgiveness {forgiven with event.atTime := 71}}
private def unrelated : Review := {later with file := .forgiveness {forgiven with conduct := "Anderer Sachverhalt"}}
private def unidentified : Review := {later with file := .unknown}
private def severalGrounds : Review := {later with thisEntitlementExtentDependsOnlyOnTheTestedGround := .unknown}
private def excluded : Review := ⟨reviewed,.noForgiveness ⟨reviewed.matter.scope,conduct,reviewed.matter.opening.name,.yes⟩,.yes⟩
private def duplicateMarker : Review :=
  {later with file := .forgiveness {forgiven with event.name := reviewed.disposition.executed.name}}
private def proofAlias : Review :=
  {later with claimed.proof := reviewed.proof.map (fun p => {p with asserted.name := forgiven.event.name})}
private def noGround : Review :=
  let act := reviewed.ground.conduct
  let u : CompulsoryShareDeprivation.Unreasonableness := ⟨act.claim,conduct,"Rechtlich konkret bezeichneter Grund",
    ⟨"Unzumutbarkeitsgrund U10",70,.yes⟩,.yes,.yes⟩
  let j : CompulsoryShareDeprivation.Judgment := ⟨act.claim,conduct,act.actor,"Strafsache F32",
    ⟨"Rechtskräftig gewordene Entscheidung G19",102,.yes⟩,⟨"Rechtskraft R73",124,.yes⟩,.yes,.yes⟩
  {later with claimed.ground := .conviction act u j (.months 6) .yes .yes}
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

set_option maxHeartbeats 90000000
set_option maxRecDepth 18000

theorem forgiveness_of_this_ground_before_or_after_the_will_has_different_operative_objects :
    reviewed.candidateAtOpening.established && later.extinguished.established && later.annulled.established &&
    later.beforeDisposition.established false && later.remainsOnProvenGround.established false &&
    earlier.extinguished.established && earlier.beforeDisposition.established && earlier.annulled.established false := by decide +kernel

theorem exact_original_scope_and_the_absence_of_forgiveness_keep_other_claims_open :
    excluded.remainsOnProvenGround.established && excluded.extinguished.established false &&
    openGuard unidentified.remainsOnProvenGround && openGuard unrelated.remainsOnProvenGround &&
    openGuard severalGrounds.annulled && severalGrounds.extinguished.established && disputed duplicateMarker.annulled := by decide +kernel

theorem actual_forgiveness_cannot_extinguish_a_power_with_no_material_basis :
    noGround.forgivenessOfThisGround.established && noGround.extinguished.established false &&
    noGround.annulled.established false && disputed proofAlias.annulled := by decide +kernel

private def row (id description : String) (r : Review) : PackageCase :=
  ⟨"CSFG-" ++ id,description,r.findings,some r.claimed.matter.claimant.estate.asOf,[],
   ["Die rechtliche Feststellung der Verzeihung wird dem konkreten Sachgrund zugeordnet. Weitere selbständige Gründe werden einzeln geprüft."]⟩

def cases : List PackageCase := [
  row "FORGIVEN-AFTER-THE-WILL" "Der Erblasser verzeiht den vollständig belegten Grund der testamentarischen Entziehung erst nach Errichtung und vor dem Erbfall." later,
  row "FORGIVEN-BEFORE-THE-WILL" "Der Erblasser hatte das genau bezeichnete Verhalten schon vor Abgabe der späteren Verfügung verziehen." earlier,
  row "DIFFERENT-INCIDENT-FORGIVEN" "Für einen anderen Vorfall ist Verzeihung belegt. Ob der tatsächlich geprüfte Entziehungsgrund verziehen wurde, bleibt offen." unrelated,
  row "UNRESOLVED-FORGIVENESS" "Die Akte hat die mögliche Verzeihung des genau bezeichneten Grunds noch nicht geprüft." unidentified,
  row "SEVERAL-POSSIBLE-GROUNDS" "Der konkrete Sachgrund ist verziehen. Ob die Klausel daneben selbständig auf einem anderen Grund beruht, bleibt offen." severalGrounds,
  row "NO-FORGIVENESS-IN-COMPLETE-SCOPE" "Für den nachgewiesenen, konkret bezeichneten Grund ist rechtliche Verzeihung bis zum Erbfall ausdrücklich ausgeschlossen." excluded,
  row "DUPLICATED-WILL-AND-FORGIVENESS-EVENT" "Die belegte Verzeihung und ein früherer separat belegter Errichtungsakt tragen widersprüchlich dieselbe Ereigniskennung." duplicateMarker,
  row "FORGIVENESS-AND-ASSERTION-SAME-EVENT-KEY" "Die belegte Verzeihung und die später festgestellte Berufung auf die konkret betroffene Klausel haben zwei verschiedene gesicherte Zeitpunkte und dieselbe Belegkennung." proofAlias,
  row "NO-MATERIAL-POWER-TO-EXTINGUISH" "Der Erblasser hat konkret verziehen. Die belegte, mit sechs Monaten unter einem Jahr liegende Freiheitsstrafe erfüllt losgelöst davon die Voraussetzungen der Entziehung nicht." noGround]

end Examples

def package : Package := ⟨"compulsory-share-forgiveness","Verzeihung und Pflichtteilsentziehung nach § 2337 BGB",Examples.cases⟩

end GermanLegalLean.BGB.CompulsoryShareForgiveness
