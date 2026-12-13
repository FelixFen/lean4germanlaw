import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.StateProtectionThree

open BGB (Branch Package PackageCase)
open Mitigation (Range)

-- § 91a
abbrev s91a := "stgb.91a.1.state-protection-offences-apply-only-to-domestic-activity"
-- § 92
abbrev s92A1 := "stgb.92.1.1.impairing-the-existence-of-the-federal-republic"
abbrev s92A2H := "stgb.92.2.1.constitutional-principles-defined"
abbrev s92p1 := "stgb.92.2.1.1.popular-sovereignty-and-elections"
abbrev s92p2 := "stgb.92.2.1.2.legislation-bound-to-the-constitutional-order"
abbrev s92p3 := "stgb.92.2.1.3.parliamentary-opposition"
abbrev s92p4 := "stgb.92.2.1.4.removable-and-accountable-government"
abbrev s92p5 := "stgb.92.2.1.5.independent-courts"
abbrev s92p6 := "stgb.92.2.1.6.exclusion-of-tyranny-and-arbitrary-rule"
abbrev s92A3H := "stgb.92.3.1.efforts-defined"
abbrev s92e1 := "stgb.92.3.1.1.efforts-against-the-existence"
abbrev s92e2 := "stgb.92.3.1.2.efforts-against-the-security"
abbrev s92e3 := "stgb.92.3.1.3.efforts-against-constitutional-principles"
-- § 92a
abbrev s92aH := "stgb.92a.1.imprisonment-of-six-months-for-an-offence-of-this-section"
abbrev s92aF := "stgb.92a.1.loss-of-public-offices-and-voting-rights"
-- § 92b
abbrev s92bH := "stgb.92b.1.1.offence-of-this-section-committed"
abbrev s92bn1 := "stgb.92b.1.1.1.objects-produced-or-used-for-the-offence"
abbrev s92bn2 := "stgb.92b.1.1.2.objects-to-which-the-offence-relates"
abbrev s92bF := "stgb.92b.1.1.confiscation-may-be-ordered"
abbrev s92bS2 := "stgb.92b.1.2.paragraph-74a-applies"
-- § 93
abbrev s93A1 := "stgb.93.1.1.state-secrets-defined"
abbrev s93A2 := "stgb.93.2.1.illegal-secrets-are-no-state-secrets"
-- § 94
abbrev s94H := "stgb.94.1.1.disclosing-a-state-secret"
abbrev s94n1 := "stgb.94.1.1.1.communicating-to-a-foreign-power"
abbrev s94n2 := "stgb.94.1.1.2.letting-reach-an-unauthorised-person-or-publishing"
abbrev s94P := "stgb.94.1.1.purpose-to-disadvantage-or-favour"
abbrev s94G := "stgb.94.1.1.causing-danger-of-grave-disadvantage"
abbrev s94T := "stgb.94.1.1.punishment-for-treason"
abbrev s94A2S1 := "stgb.94.2.1.especially-serious-cases-life-or-five-years"
abbrev s94A2S2 := "stgb.94.2.2.regular-examples-of-especially-serious-cases"
abbrev s94b1 := "stgb.94.2.2.1.abusing-a-responsible-position"
abbrev s94b2 := "stgb.94.2.2.2.danger-of-especially-grave-disadvantage"
-- § 95
abbrev s95H := "stgb.95.1.1.revealing-an-officially-secret-state-secret"
abbrev s95G := "stgb.95.1.1.causing-danger-of-grave-disadvantage"
abbrev s95T := "stgb.95.1.1.punishment-for-revealing-state-secrets"
abbrev s95S := "stgb.95.1.1.subsidiary-to-treason"
abbrev s95A2 := "stgb.95.2.1.attempt-is-punishable"
abbrev s95A3S1 := "stgb.95.3.1.especially-serious-cases-one-to-ten-years"
abbrev s95A3S2 := "stgb.95.3.2.regular-examples-as-in-treason"
-- § 96
abbrev s96A1H := "stgb.96.1.1.obtaining-a-state-secret-to-betray-it"
abbrev s96A1T := "stgb.96.1.1.punishment-for-treasonous-espionage"
abbrev s96A2H := "stgb.96.2.1.obtaining-an-officially-secret-state-secret-to-reveal-it"
abbrev s96A2T := "stgb.96.2.1.punishment-for-espionage-of-state-secrets"
abbrev s96A2S2 := "stgb.96.2.2.attempt-is-punishable"
-- § 97
abbrev s97A1H := "stgb.97.1.1.letting-an-officially-secret-state-secret-reach-an-unauthorised-person"
abbrev s97A1T := "stgb.97.1.1.punishment-for-negligent-endangerment"
abbrev s97A2H := "stgb.97.2.1.grossly-negligent-letting-reach-by-the-keeper"
abbrev s97A2T := "stgb.97.2.1.punishment-for-gross-negligence-of-the-keeper"
abbrev s97A3 := "stgb.97.3.1.prosecution-only-with-authorisation-of-the-government"
-- § 97a
abbrev s97aS1 := "stgb.97a.1.communicating-an-illegal-secret-to-a-foreign-power"
abbrev s97aT := "stgb.97a.1.punishment-like-treason"
abbrev s97aS2 := "stgb.97a.2.obtaining-an-illegal-secret-to-communicate-it"
-- § 97b
abbrev s97bH := "stgb.97b.1.1.mistaken-assumption-of-an-illegal-secret"
abbrev s97bn1 := "stgb.97b.1.1.1.mistake-is-blameworthy"
abbrev s97bn2 := "stgb.97b.1.1.2.no-intent-to-counter-the-supposed-violation"
abbrev s97bn3 := "stgb.97b.1.1.3.act-is-not-an-appropriate-means"
abbrev s97bT := "stgb.97b.1.1.punishment-under-the-named-provisions"
abbrev s97bS2 := "stgb.97b.1.2.regularly-not-appropriate-without-appeal-to-a-member-of-the-bundestag"
abbrev s97bA2S1 := "stgb.97b.2.1.officials-and-soldiers-punished-without-appeal-to-a-superior"
abbrev s97bA2S2 := "stgb.97b.2.2.persons-under-special-duty-treated-alike"

def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }
def lifeOr (lo hi : Nat) : String := s!"lebenslange Freiheitsstrafe oder {(span lo hi).text}"

structure Act where
  actor : String
  intent : Evidence := .yes
  authorised : Evidence := .no
  beginsDirectly : Evidence := .no
  especiallySevere : Evidence := .no
  -- § 91a
  offence84to87 : Evidence := .no
  domesticActivity : Evidence := .no
  -- § 92
  endsIndependence : Evidence := .no
  endsUnity : Evidence := .no
  splitsTerritory : Evidence := .no
  popularRule : Evidence := .no
  boundLegislation : Evidence := .no
  opposition : Evidence := .no
  removableGovernment : Evidence := .no
  independentCourts : Evidence := .no
  noTyranny : Evidence := .no
  worksTowards : Evidence := .no
  existenceHarmed : Evidence := .no
  threatensExternal : Evidence := .no
  threatensInternal : Evidence := .no
  attacksPrinciple : Evidence := .no
  principleAtStake : Evidence := .no
  -- §§ 92a, 92b
  sectionOffence : Evidence := .no
  sentence6 : Evidence := .no
  produced : Evidence := .no
  used : Evidence := .no
  destined : Evidence := .no
  relatesToListed : Evidence := .no
  thirdParty : Evidence := .no
  -- § 93
  factOrObject : Evidence := .no
  restrictedCircle : Evidence := .no
  mustBeSecret : Evidence := .no
  violatesOrder : Evidence := .no
  violatesArms : Evidence := .no
  hiddenFromPartners : Evidence := .no
  -- §§ 94 bis 97
  tellsForeign : Evidence := .no
  letsReach : Evidence := .no
  toDisadvantage : Evidence := .no
  danger : Evidence := .no
  abuses : Evidence := .no
  gravestDanger : Evidence := .no
  officialSecret : Evidence := .no
  obtains : Evidence := .no
  toBetray : Evidence := .no
  toReveal : Evidence := .no
  negligentDanger : Evidence := .no
  byOffice : Evidence := .no
  grossNegligence : Evidence := .no
  -- §§ 97a, 97b
  toTellForeign : Evidence := .no
  mistaken : Evidence := .no
  blamable : Evidence := .no
  counters : Evidence := .no
  appropriate : Evidence := .no
  appealedMember : Evidence := .no
  exception : Evidence := .no
  official : Evidence := .no
  soldier : Evidence := .no
  entrusted : Evidence := .no
  appealedSuperior : Evidence := .no
  dutyBound : Evidence := .no
  bound353b : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.intent3 (h : Act) (s : String) : Guard := f "Vorsatz" h.intent s
def Act.attempt (h : Act) (s : String) (g : Guard) : Guard :=
  .all [h.intent3 s, f "Setzt unmittelbar zur Tat an" h.beginsDirectly s, g]

-- § 91a
def Act.scope91a (h : Act) (s : String) : Guard := .all [
  f "Tat nach § 84, § 85 oder § 87" h.offence84to87 s,
  f "Durch eine im räumlichen Geltungsbereich dieses Gesetzes ausgeübte Tätigkeit begangen" h.domesticActivity s]

-- § 92
def Act.existence92 (h : Act) (s : String) : Guard := .any [
  f "Hebt die Freiheit der Bundesrepublik von fremder Botmäßigkeit auf" h.endsIndependence s,
  f "Beseitigt die staatliche Einheit der Bundesrepublik" h.endsUnity s,
  f "Trennt ein zur Bundesrepublik gehörendes Gebiet ab" h.splitsTerritory s]
def Act.p1 (h : Act) (s : String) : Guard :=
  f "Recht des Volkes, die Staatsgewalt in Wahlen und Abstimmungen und durch besondere Organe auszuüben und die Volksvertretung zu wählen" h.popularRule s
def Act.p2 (h : Act) (s : String) : Guard :=
  f "Bindung der Gesetzgebung an die verfassungsmäßige Ordnung und der vollziehenden Gewalt und Rechtsprechung an Gesetz und Recht" h.boundLegislation s
def Act.p3 (h : Act) (s : String) : Guard :=
  f "Recht auf Bildung und Ausübung einer parlamentarischen Opposition" h.opposition s
def Act.p4 (h : Act) (s : String) : Guard :=
  f "Ablösbarkeit der Regierung und ihre Verantwortlichkeit gegenüber der Volksvertretung" h.removableGovernment s
def Act.p5 (h : Act) (s : String) : Guard := f "Unabhängigkeit der Gerichte" h.independentCourts s
def Act.p6 (h : Act) (s : String) : Guard := f "Ausschluß jeder Gewalt- und Willkürherrschaft" h.noTyranny s
def Act.principle92 (h : Act) (s : String) : Guard :=
  .any [h.p1 s, h.p2 s, h.p3 s, h.p4 s, h.p5 s, h.p6 s]
def Act.works92 (h : Act) (s : String) : Guard :=
  f "Träger der Bestrebungen arbeiten darauf hin" h.worksTowards s
def Act.effortExistence (h : Act) (s : String) : Guard := .all [h.works92 s,
  f "Beeinträchtigt den Bestand der Bundesrepublik (Absatz 1)" h.existenceHarmed s]
def Act.effortSecurity (h : Act) (s : String) : Guard := .all [h.works92 s, .any [
  f "Beeinträchtigt die äußere Sicherheit der Bundesrepublik" h.threatensExternal s,
  f "Beeinträchtigt die innere Sicherheit der Bundesrepublik" h.threatensInternal s]]
def Act.effortPrinciple (h : Act) (s : String) : Guard := .all [h.works92 s,
  f "Beseitigt, setzt außer Geltung oder untergräbt" h.attacksPrinciple s,
  f "Einen Verfassungsgrundsatz (Absatz 2)" h.principleAtStake s]

-- §§ 92a, 92b
def Act.offenceOfSection (h : Act) (s : String) : Guard := f "Straftat nach diesem Abschnitt" h.sectionOffence s
def Act.side92a (h : Act) (s : String) : Guard := .all [h.offenceOfSection s,
  f "Freiheitsstrafe von mindestens sechs Monaten" h.sentence6 s]
def Act.nr192b (h : Act) (s : String) : Guard := .any [
  f "Durch die Tat hervorgebracht" h.produced s,
  f "Zur Begehung oder Vorbereitung der Tat gebraucht" h.used s,
  f "Zur Begehung oder Vorbereitung der Tat bestimmt gewesen" h.destined s]
def Act.nr292b (h : Act) (s : String) : Guard :=
  f "Gegenstand, auf den sich eine Straftat nach den §§ 80a, 86, 86a, 89a bis 91 bezieht" h.relatesToListed s
def Act.confiscate92b (h : Act) (s : String) : Guard :=
  .all [h.offenceOfSection s, .any [h.nr192b s, h.nr292b s]]
def Act.third92b (h : Act) (s : String) : Guard := .all [h.confiscate92b s,
  f "Einziehung betrifft einen Gegenstand eines Dritten (§ 74a)" h.thirdParty s]

-- § 93
def Act.base93 (h : Act) (s : String) : Guard := .all [
  f "Tatsache, Gegenstand oder Erkenntnis" h.factOrObject s,
  f "Nur einem begrenzten Personenkreis zugänglich" h.restrictedCircle s,
  f "Muss vor einer fremden Macht geheimgehalten werden, um die Gefahr eines schweren Nachteils für die äußere Sicherheit abzuwenden" h.mustBeSecret s]
def Act.illegal93 (h : Act) (s : String) : Guard := .any [
  f "Verstößt gegen die freiheitliche demokratische Grundordnung" h.violatesOrder s,
  .all [f "Verstößt gegen zwischenstaatlich vereinbarte Rüstungsbeschränkungen" h.violatesArms s,
    f "Unter Geheimhaltung gegenüber den Vertragspartnern" h.hiddenFromPartners s]]
def Act.secret93 (h : Act) (s : String) : Guard := .all [h.base93 s, .neg (h.illegal93 s)]

-- § 94
def Act.nr194 (h : Act) (s : String) : Guard :=
  f "Teilt das Staatsgeheimnis einer fremden Macht oder einem ihrer Mittelsmänner mit" h.tellsForeign s
def Act.nr294 (h : Act) (s : String) : Guard :=
  f "Lässt es sonst an einen Unbefugten gelangen oder macht es öffentlich bekannt" h.letsReach s
def Act.purpose94 (h : Act) (s : String) : Guard :=
  f "Um die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen" h.toDisadvantage s
def Act.danger94 (h : Act) (s : String) : Guard :=
  f "Führt dadurch die Gefahr eines schweren Nachteils für die äußere Sicherheit herbei" h.danger s
def Act.off94 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.secret93 s, .any [h.nr194 s, h.nr294 s], h.purpose94 s, h.danger94 s]
def Act.ex194 (h : Act) (s : String) : Guard :=
  f "Missbraucht eine verantwortliche Stellung, die ihn zur Wahrung von Staatsgeheimnissen besonders verpflichtet" h.abuses s
def Act.ex294 (h : Act) (s : String) : Guard :=
  f "Führt die Gefahr eines besonders schweren Nachteils für die äußere Sicherheit herbei" h.gravestDanger s
def Act.severe (h : Act) (s : String) (g : Guard) : Guard :=
  .all [g, f "Besonders schwerer Fall" h.especiallySevere s]
def Act.regular (h : Act) (s : String) (g : Guard) : Guard := .all [g, .any [h.ex194 s, h.ex294 s]]

-- § 95
def Act.official95 (h : Act) (s : String) : Guard :=
  f "Von einer amtlichen Stelle oder auf deren Veranlassung geheimgehalten" h.officialSecret s
def Act.reach95 (h : Act) (s : String) : Guard :=
  f "Lässt an einen Unbefugten gelangen oder macht öffentlich bekannt" h.letsReach s
def Act.subsidiary95 (h : Act) (s : String) : Guard := .neg (h.off94 s)
def Act.off95 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.secret93 s, h.official95 s, h.reach95 s, h.danger94 s, h.subsidiary95 s]
def Act.attempt95 (h : Act) (s : String) : Guard :=
  h.attempt s (.all [h.secret93 s, h.official95 s, h.reach95 s, h.subsidiary95 s])

-- § 96
def Act.off96a1 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.secret93 s,
  f "Verschafft sich das Staatsgeheimnis" h.obtains s, f "Um es zu verraten (§ 94)" h.toBetray s]
def Act.off96a2 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.secret93 s, h.official95 s,
  f "Verschafft sich das Staatsgeheimnis" h.obtains s, f "Um es zu offenbaren (§ 95)" h.toReveal s]
def Act.attempt96 (h : Act) (s : String) : Guard :=
  h.attempt s (.all [h.secret93 s, h.official95 s, f "Um es zu offenbaren (§ 95)" h.toReveal s])

-- § 97
def Act.negl97 (h : Act) (s : String) : Guard :=
  f "Verursacht dadurch fahrlässig die Gefahr eines schweren Nachteils für die äußere Sicherheit" h.negligentDanger s
def Act.off97a1 (h : Act) (s : String) : Guard :=
  .all [h.intent3 s, h.secret93 s, h.official95 s, h.reach95 s, h.negl97 s]
def Act.off97a2 (h : Act) (s : String) : Guard := .all [h.secret93 s, h.official95 s,
  f "Kraft Amtes, Dienststellung oder amtlichen Auftrags zugänglich gewesen" h.byOffice s,
  f "Lässt leichtfertig an einen Unbefugten gelangen" h.grossNegligence s, h.negl97 s]
def Act.prosecutable97 (h : Act) (s : String) : Guard := .all [.any [h.off97a1 s, h.off97a2 s],
  f "Ermächtigung der Bundesregierung liegt vor" h.authorised s]

-- § 97a
def Act.illegalSecret (h : Act) (s : String) : Guard := .all [h.base93 s, h.illegal93 s]
def Act.off97aS1 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.illegalSecret s, h.nr194 s, h.danger94 s]
def Act.off97aS2 (h : Act) (s : String) : Guard := .all [h.intent3 s, h.illegalSecret s,
  f "Verschafft sich das Geheimnis" h.obtains s,
  f "Um es einer fremden Macht oder einem ihrer Mittelsmänner mitzuteilen" h.toTellForeign s]

-- § 97b
def Act.base97b (h : Act) (s : String) : Guard := .all [
  .any [h.off94 s, h.off95 s, h.off96a1 s, h.off96a2 s, h.off97a1 s, h.off97a2 s],
  f "Irrige Annahme, das Staatsgeheimnis sei ein Geheimnis der in § 97a bezeichneten Art" h.mistaken s]
def Act.n197b (h : Act) (s : String) : Guard := f "Der Irrtum ist ihm vorzuwerfen" h.blamable s
def Act.n297b (h : Act) (s : String) : Guard :=
  .neg (f "Handelt in der Absicht, dem vermeintlichen Verstoß entgegenzuwirken" h.counters s)
def Act.n397b (h : Act) (s : String) : Guard :=
  .neg (f "Die Tat ist nach den Umständen ein angemessenes Mittel zu diesem Zweck" h.appropriate s)
def Act.rule97b (h : Act) (s : String) : Guard := .all [
  .neg (f "Hat zuvor ein Mitglied des Bundestages um Abhilfe angerufen" h.appealedMember s),
  .neg (f "Ausnahme vom Regelfall" h.exception s)]
def Act.off97b1 (h : Act) (s : String) : Guard :=
  .all [h.base97b s, .any [h.n197b s, h.n297b s, h.n397b s, h.rule97b s]]
def Act.superior97b (h : Act) (s : String) (g : Guard) : Guard := .all [h.base97b s, g,
  f "Staatsgeheimnis dienstlich anvertraut oder zugänglich" h.entrusted s,
  .neg (f "Hat zuvor einen Dienst- oder Disziplinarvorgesetzten um Abhilfe angerufen" h.appealedSuperior s)]
def Act.off97bA2S1 (h : Act) (s : String) : Guard := h.superior97b s (.any [
  f "Amtsträger" h.official s, f "Soldat der Bundeswehr" h.soldier s])
def Act.off97bA2S2 (h : Act) (s : String) : Guard := h.superior97b s (.any [
  f "Für den öffentlichen Dienst besonders Verpflichteter" h.dutyBound s,
  f "Im Sinne des § 353b Abs. 2 Verpflichteter" h.bound353b s])

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let tl := fun (name : String) (txt : String) => s!"{name}: {txt}"
  [b "stgb-91a-1" s91a "Die §§ 84, 85 und 87 gelten für die Tat, weil sie durch eine inländische Tätigkeit begangen wurde" (h.scope91a s91a),
   b "stgb-92-1" s92A1 "Beeinträchtigung des Bestands der Bundesrepublik" (h.existence92 s92A1),
   b "stgb-92-2-h" s92A2H "Verfassungsgrundsatz im Sinne dieses Gesetzes" (h.principle92 s92A2H),
   b "stgb-92-2-1" s92p1 "Volkssouveränität und allgemeine, freie, geheime Wahl" (h.p1 s92p1),
   b "stgb-92-2-2" s92p2 "Bindung von Gesetzgebung, vollziehender Gewalt und Rechtsprechung" (h.p2 s92p2),
   b "stgb-92-2-3" s92p3 "Parlamentarische Opposition" (h.p3 s92p3),
   b "stgb-92-2-4" s92p4 "Ablösbarkeit und Verantwortlichkeit der Regierung" (h.p4 s92p4),
   b "stgb-92-2-5" s92p5 "Unabhängigkeit der Gerichte" (h.p5 s92p5),
   b "stgb-92-2-6" s92p6 "Ausschluß jeder Gewalt- und Willkürherrschaft" (h.p6 s92p6),
   b "stgb-92-3-h" s92A3H "Bestrebungen im Sinne dieses Gesetzes"
     (.any [h.effortExistence s92A3H, h.effortSecurity s92A3H, h.effortPrinciple s92A3H]),
   b "stgb-92-3-1" s92e1 "Bestrebungen gegen den Bestand der Bundesrepublik" (h.effortExistence s92e1),
   b "stgb-92-3-2" s92e2 "Bestrebungen gegen die Sicherheit der Bundesrepublik" (h.effortSecurity s92e2),
   b "stgb-92-3-3" s92e3 "Bestrebungen gegen Verfassungsgrundsätze" (h.effortPrinciple s92e3),
   b "stgb-92a-h" s92aH "Voraussetzungen der Nebenfolgen liegen vor" (h.side92a s92aH),
   b "stgb-92a-f" s92aF "Aberkennung der Amtsfähigkeit, der Wählbarkeit und des Stimmrechts (§ 45 Abs. 2 und 5) möglich" (h.side92a s92aF),
   b "stgb-92b-h" s92bH "Straftat nach diesem Abschnitt begangen" (h.offenceOfSection s92bH),
   b "stgb-92b-1" s92bn1 "Tatprodukte, Tatmittel und Tatobjekte der Nummer 1" (h.nr192b s92bn1),
   b "stgb-92b-2" s92bn2 "Beziehungsgegenstände der Nummer 2" (h.nr292b s92bn2),
   b "stgb-92b-f" s92bF "Einziehung möglich" (h.confiscate92b s92bF),
   b "stgb-92b-s2" s92bS2 "Einziehung auch bei einem Dritten nach § 74a möglich" (h.third92b s92bS2),
   b "stgb-93-1" s93A1 "Staatsgeheimnis" (h.secret93 s93A1),
   b "stgb-93-2" s93A2 "Verstoß gegen die freiheitliche demokratische Grundordnung oder Rüstungsbeschränkungen: kein Staatsgeheimnis" (h.illegal93 s93A2),
   b "stgb-94-1-h" s94H "Verfügung über ein Staatsgeheimnis" (.all [h.intent3 s94H, h.secret93 s94H]),
   b "stgb-94-1-1" s94n1 "Mitteilen an eine fremde Macht oder ihren Mittelsmann" (h.nr194 s94n1),
   b "stgb-94-1-2" s94n2 "Gelangenlassen an einen Unbefugten oder öffentliches Bekanntmachen" (h.nr294 s94n2),
   b "stgb-94-1-p" s94P "Absicht, die Bundesrepublik zu benachteiligen oder eine fremde Macht zu begünstigen" (h.purpose94 s94P),
   b "stgb-94-1-g" s94G "Gefahr eines schweren Nachteils für die äußere Sicherheit" (h.danger94 s94G),
   b "stgb-94-1-t" s94T (t "Landesverrat" (span 12 180)) (h.off94 s94T),
   b "stgb-94-2-1" s94A2S1 (tl "Besonders schwerer Fall des Landesverrats" (lifeOr 60 180)) (h.severe s94A2S1 (h.off94 s94A2S1)),
   b "stgb-94-2-2" s94A2S2 "Regelmäßig ein besonders schwerer Fall" (h.regular s94A2S2 (h.off94 s94A2S2)),
   b "stgb-94-2-r1" s94b1 "Missbrauch einer verantwortlichen Stellung" (h.ex194 s94b1),
   b "stgb-94-2-r2" s94b2 "Gefahr eines besonders schweren Nachteils" (h.ex294 s94b2),
   b "stgb-95-1-h" s95H "Offenbaren eines amtlich geheimgehaltenen Staatsgeheimnisses"
     (.all [h.intent3 s95H, h.secret93 s95H, h.official95 s95H, h.reach95 s95H]),
   b "stgb-95-1-g" s95G "Gefahr eines schweren Nachteils für die äußere Sicherheit" (h.danger94 s95G),
   b "stgb-95-1-t" s95T (t "Offenbaren von Staatsgeheimnissen" (span 6 60)) (h.off95 s95T),
   b "stgb-95-1-s" s95S "Tat ist nicht nach § 94 mit Strafe bedroht" (h.subsidiary95 s95S),
   b "stgb-95-2" s95A2 "Versuch ist strafbar" (h.attempt95 s95A2),
   b "stgb-95-3-1" s95A3S1 (t "Besonders schwerer Fall des Offenbarens" (span 12 120)) (h.severe s95A3S1 (h.off95 s95A3S1)),
   b "stgb-95-3-2" s95A3S2 "Regelmäßig ein besonders schwerer Fall nach § 94 Abs. 2 Satz 2" (h.regular s95A3S2 (h.off95 s95A3S2)),
   b "stgb-96-1-h" s96A1H "Verschaffen eines Staatsgeheimnisses, um es zu verraten" (h.off96a1 s96A1H),
   b "stgb-96-1-t" s96A1T (t "Landesverräterische Ausspähung" (span 12 120)) (h.off96a1 s96A1T),
   b "stgb-96-2-h" s96A2H "Verschaffen eines amtlich geheimgehaltenen Staatsgeheimnisses, um es zu offenbaren" (h.off96a2 s96A2H),
   b "stgb-96-2-t" s96A2T (t "Auskundschaften von Staatsgeheimnissen" (span 6 60)) (h.off96a2 s96A2T),
   b "stgb-96-2-s2" s96A2S2 "Versuch ist strafbar" (h.attempt96 s96A2S2),
   b "stgb-97-1-h" s97A1H "Gelangenlassen eines amtlich geheimgehaltenen Staatsgeheimnisses mit fahrlässiger Gefährdung" (h.off97a1 s97A1H),
   b "stgb-97-1-t" s97A1T (t "Preisgabe von Staatsgeheimnissen" (upTo 60)) (h.off97a1 s97A1T),
   b "stgb-97-2-h" s97A2H "Leichtfertiges Gelangenlassen durch den Geheimnisträger mit fahrlässiger Gefährdung" (h.off97a2 s97A2H),
   b "stgb-97-2-t" s97A2T (t "Leichtfertige Preisgabe von Staatsgeheimnissen" (upTo 36)) (h.off97a2 s97A2T),
   b "stgb-97-3" s97A3 "Verfolgung nur mit Ermächtigung der Bundesregierung" (h.prosecutable97 s97A3),
   b "stgb-97a-1-h" s97aS1 "Mitteilen eines illegalen Geheimnisses an eine fremde Macht" (h.off97aS1 s97aS1),
   b "stgb-97a-1-t" s97aT (t "Verrat illegaler Geheimnisse, bestraft wie Landesverrat" (span 12 180)) (h.off97aS1 s97aT),
   b "stgb-97a-2" s97aS2 (t "Verschaffen eines illegalen Geheimnisses, um es einer fremden Macht mitzuteilen" (span 12 120)) (h.off97aS2 s97aS2),
   b "stgb-97b-1-h" s97bH "Tat der §§ 94 bis 97 in irriger Annahme eines illegalen Geheimnisses" (h.base97b s97bH),
   b "stgb-97b-1-1" s97bn1 "Der Irrtum ist vorzuwerfen" (h.n197b s97bn1),
   b "stgb-97b-1-2" s97bn2 "Keine Absicht, dem vermeintlichen Verstoß entgegenzuwirken" (h.n297b s97bn2),
   b "stgb-97b-1-3" s97bn3 "Kein angemessenes Mittel zu diesem Zweck" (h.n397b s97bn3),
   b "stgb-97b-1-t" s97bT "Bestrafung nach den §§ 94 bis 97" (h.off97b1 s97bT),
   b "stgb-97b-1-s2" s97bS2 "Regelmäßig kein angemessenes Mittel ohne vorherige Anrufung eines Mitglieds des Bundestages" (h.rule97b s97bS2),
   b "stgb-97b-2-s1" s97bA2S1 "Amtsträger oder Soldat ohne vorherige Anrufung des Vorgesetzten bestraft" (h.off97bA2S1 s97bA2S1),
   b "stgb-97b-2-s2" s97bA2S2 "Besonders Verpflichtete ohne vorherige Anrufung des Vorgesetzten bestraft" (h.off97bA2S2 s97bA2S2)]

namespace Examples

def base : Act := { actor := "Anna Meier" }
def secret : Act := { base with factOrObject := .yes, restrictedCircle := .yes, mustBeSecret := .yes }
def treason : Act := { secret with tellsForeign := .yes, toDisadvantage := .yes, danger := .yes }
def publicTreason : Act := { secret with letsReach := .yes, toDisadvantage := .yes, danger := .yes }
def reveal : Act := { secret with officialSecret := .yes, letsReach := .yes, danger := .yes }
def spy : Act := { secret with obtains := .yes, toBetray := .yes }
def scout : Act := { secret with officialSecret := .yes, obtains := .yes, toReveal := .yes }
def careless : Act := { secret with officialSecret := .yes, letsReach := .yes, negligentDanger := .yes }
def keeper : Act := { secret with officialSecret := .yes, byOffice := .yes, grossNegligence := .yes, negligentDanger := .yes }
def illegal : Act := { base with factOrObject := .yes, restrictedCircle := .yes, mustBeSecret := .yes, violatesOrder := .yes }
def illegalLeak : Act := { illegal with tellsForeign := .yes, danger := .yes }
def illegalBuy : Act := { illegal with obtains := .yes, toTellForeign := .yes }
def mistaken : Act := { treason with mistaken := .yes }
def excused : Act := { mistaken with counters := .yes, appropriate := .yes, appealedMember := .yes }
def official : Act := { mistaken with entrusted := .yes, official := .yes }
def efforts : Act := { base with worksTowards := .yes }
def side : Act := { base with sectionOffence := .yes, sentence6 := .yes }
def seizure : Act := { base with sectionOffence := .yes, used := .yes }

theorem scope_definitions_and_consequences_need_every_element :
    (({ base with offence84to87 := .yes, domesticActivity := .yes } : Act).scope91a s91a).established ∧
    (({ base with offence84to87 := .yes } : Act).scope91a s91a).established false ∧
    (({ base with domesticActivity := .yes } : Act).scope91a s91a).established false ∧
    (({ base with endsIndependence := .yes } : Act).existence92 s92A1).established ∧
    (({ base with endsUnity := .yes } : Act).existence92 s92A1).established ∧
    (({ base with splitsTerritory := .yes } : Act).existence92 s92A1).established ∧
    (base.existence92 s92A1).established false ∧
    (({ base with noTyranny := .yes } : Act).principle92 s92A2H).established ∧
    (({ base with independentCourts := .yes, opposition := .yes } : Act).principle92 s92A2H).established ∧
    (base.principle92 s92A2H).established false ∧
    (({ efforts with existenceHarmed := .yes } : Act).effortExistence s92e1).established ∧
    (efforts.effortExistence s92e1).established false ∧
    (({ efforts with threatensInternal := .yes } : Act).effortSecurity s92e2).established ∧
    (({ base with threatensExternal := .yes } : Act).effortSecurity s92e2).established false ∧
    (({ efforts with attacksPrinciple := .yes, principleAtStake := .yes } : Act).effortPrinciple s92e3).established ∧
    (({ efforts with attacksPrinciple := .yes } : Act).effortPrinciple s92e3).established false ∧
    (side.side92a s92aF).established ∧
    (({ side with sentence6 := .no } : Act).side92a s92aF).established false ∧
    (({ side with sectionOffence := .no } : Act).side92a s92aF).established false ∧
    (seizure.confiscate92b s92bF).established ∧
    (({ seizure with used := .no, relatesToListed := .yes } : Act).confiscate92b s92bF).established ∧
    (({ seizure with sectionOffence := .no } : Act).confiscate92b s92bF).established false ∧
    (({ seizure with used := .no } : Act).confiscate92b s92bF).established false ∧
    (({ seizure with thirdParty := .yes } : Act).third92b s92bS2).established ∧
    (seizure.third92b s92bS2).established false := by
  decide +kernel

theorem state_secrets_need_circle_secrecy_and_no_illegality :
    (secret.secret93 s93A1).established ∧
    (({ secret with factOrObject := .no } : Act).secret93 s93A1).established false ∧
    (({ secret with restrictedCircle := .no } : Act).secret93 s93A1).established false ∧
    (({ secret with mustBeSecret := .no } : Act).secret93 s93A1).established false ∧
    (({ secret with violatesOrder := .yes } : Act).secret93 s93A1).established false ∧
    (({ secret with violatesOrder := .yes } : Act).illegal93 s93A2).established ∧
    (({ secret with violatesArms := .yes, hiddenFromPartners := .yes } : Act).illegal93 s93A2).established ∧
    (({ secret with violatesArms := .yes } : Act).illegal93 s93A2).established false ∧
    (({ secret with violatesArms := .yes } : Act).secret93 s93A1).established ∧
    (secret.illegal93 s93A2).established false := by
  decide +kernel

theorem treason_needs_secret_disclosure_purpose_and_danger :
    (treason.off94 s94T).established ∧
    (publicTreason.off94 s94T).established ∧
    (({ treason with factOrObject := .no } : Act).off94 s94T).established false ∧
    (({ treason with violatesOrder := .yes } : Act).off94 s94T).established false ∧
    (({ treason with tellsForeign := .no } : Act).off94 s94T).established false ∧
    (({ treason with toDisadvantage := .no } : Act).off94 s94T).established false ∧
    (({ treason with danger := .no } : Act).off94 s94T).established false ∧
    (({ treason with intent := .no } : Act).off94 s94T).established false ∧
    (({ treason with abuses := .yes } : Act).regular s94A2S2 (treason.off94 s94A2S2)).established ∧
    (({ treason with gravestDanger := .yes } : Act).regular s94A2S2 (treason.off94 s94A2S2)).established ∧
    (treason.regular s94A2S2 (treason.off94 s94A2S2)).established false ∧
    (({ treason with abuses := .yes, danger := .no } : Act).regular s94A2S2
      (({ treason with danger := .no } : Act).off94 s94A2S2)).established false ∧
    (({ treason with especiallySevere := .yes } : Act).severe s94A2S1 (treason.off94 s94A2S1)).established ∧
    (treason.severe s94A2S1 (treason.off94 s94A2S1)).established false := by
  decide +kernel

theorem revealing_espionage_and_negligence_need_official_secrecy_and_danger :
    (reveal.off95 s95T).established ∧
    (({ reveal with officialSecret := .no } : Act).off95 s95T).established false ∧
    (({ reveal with letsReach := .no } : Act).off95 s95T).established false ∧
    (({ reveal with danger := .no } : Act).off95 s95T).established false ∧
    (({ reveal with tellsForeign := .yes, toDisadvantage := .yes } : Act).off95 s95T).established false ∧
    (({ reveal with tellsForeign := .yes, toDisadvantage := .yes } : Act).off94 s94T).established ∧
    (({ reveal with danger := .no, beginsDirectly := .yes } : Act).attempt95 s95A2).established ∧
    (reveal.attempt95 s95A2).established false ∧
    (({ reveal with abuses := .yes } : Act).regular s95A3S2 (reveal.off95 s95A3S2)).established ∧
    (spy.off96a1 s96A1T).established ∧
    (({ spy with toBetray := .no } : Act).off96a1 s96A1T).established false ∧
    (({ spy with obtains := .no } : Act).off96a1 s96A1T).established false ∧
    (scout.off96a2 s96A2T).established ∧
    (({ scout with officialSecret := .no } : Act).off96a2 s96A2T).established false ∧
    (({ scout with toReveal := .no } : Act).off96a2 s96A2T).established false ∧
    (({ scout with obtains := .no, beginsDirectly := .yes } : Act).attempt96 s96A2S2).established ∧
    (scout.attempt96 s96A2S2).established false ∧
    (careless.off97a1 s97A1T).established ∧
    (({ careless with negligentDanger := .no } : Act).off97a1 s97A1T).established false ∧
    (({ careless with officialSecret := .no } : Act).off97a1 s97A1T).established false ∧
    (keeper.off97a2 s97A2T).established ∧
    (({ keeper with byOffice := .no } : Act).off97a2 s97A2T).established false ∧
    (({ keeper with grossNegligence := .no } : Act).off97a2 s97A2T).established false ∧
    (({ keeper with authorised := .yes } : Act).prosecutable97 s97A3).established ∧
    (keeper.prosecutable97 s97A3).established false := by
  decide +kernel

theorem illegal_secrets_and_mistaken_assumption_need_every_element :
    (illegalLeak.off97aS1 s97aT).established ∧
    (({ illegalLeak with violatesOrder := .no } : Act).off97aS1 s97aT).established false ∧
    (({ illegalLeak with tellsForeign := .no } : Act).off97aS1 s97aT).established false ∧
    (({ illegalLeak with danger := .no } : Act).off97aS1 s97aT).established false ∧
    (illegalBuy.off97aS2 s97aS2).established ∧
    (({ illegalBuy with toTellForeign := .no } : Act).off97aS2 s97aS2).established false ∧
    (excused.off97b1 s97bT).established false ∧
    (({ excused with blamable := .yes } : Act).off97b1 s97bT).established ∧
    (({ excused with counters := .no } : Act).off97b1 s97bT).established ∧
    (({ excused with appropriate := .no } : Act).off97b1 s97bT).established ∧
    (({ excused with appealedMember := .no } : Act).off97b1 s97bT).established ∧
    (({ excused with appealedMember := .no, exception := .yes } : Act).off97b1 s97bT).established false ∧
    (({ excused with mistaken := .no, blamable := .yes } : Act).off97b1 s97bT).established false ∧
    (({ excused with tellsForeign := .no } : Act).off97b1 s97bT).established false ∧
    (official.off97bA2S1 s97bA2S1).established ∧
    (({ official with official := .no } : Act).off97bA2S1 s97bA2S1).established false ∧
    (({ official with official := .no, soldier := .yes } : Act).off97bA2S1 s97bA2S1).established ∧
    (({ official with entrusted := .no } : Act).off97bA2S1 s97bA2S1).established false ∧
    (({ official with appealedSuperior := .yes } : Act).off97bA2S1 s97bA2S1).established false ∧
    (({ official with official := .no, dutyBound := .yes } : Act).off97bA2S2 s97bA2S2).established ∧
    (({ official with official := .no, bound353b := .yes } : Act).off97bA2S2 s97bA2S2).established ∧
    (official.off97bA2S2 s97bA2S2).established false := by
  decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Eigenschaft als Staatsgeheimnis, Art der Weitergabe, Absicht und Gefahr, amtliche Geheimhaltung, Erfordernis einer Ermächtigung, besonders schwere Fälle, Vorstellungen über illegale Geheimnisse sowie Voraussetzungen der Nebenfolgen und der Einziehung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "91a-domestic" "Der Täter begeht eine Tat nach § 87 durch eine im Inland ausgeübte Tätigkeit." { base with offence84to87 := .yes, domesticActivity := .yes },
  demo "91a-abroad" "Die Tätigkeit wird nur im Ausland ausgeübt." { base with offence84to87 := .yes },
  demo "92-independence" "Eine Handlung hebt die Freiheit der Bundesrepublik von fremder Botmäßigkeit auf." { base with endsIndependence := .yes },
  demo "92-unity" "Eine Handlung beseitigt die staatliche Einheit der Bundesrepublik." { base with endsUnity := .yes },
  demo "92-territory" "Eine Handlung trennt ein zur Bundesrepublik gehörendes Gebiet ab." { base with splitsTerritory := .yes },
  demo "92-no-impairment" "Keine der Handlungen beeinträchtigt den Bestand der Bundesrepublik." base,
  demo "92-elections" "Der Gegenstand ist das Recht des Volkes, in Wahlen und Abstimmungen die Staatsgewalt auszuüben." { base with popularRule := .yes },
  demo "92-binding" "Der Gegenstand ist die Bindung der Staatsgewalt an Gesetz und Recht." { base with boundLegislation := .yes },
  demo "92-opposition" "Der Gegenstand ist das Recht auf parlamentarische Opposition." { base with opposition := .yes },
  demo "92-removable" "Der Gegenstand ist die Ablösbarkeit der Regierung." { base with removableGovernment := .yes },
  demo "92-courts" "Der Gegenstand ist die Unabhängigkeit der Gerichte." { base with independentCourts := .yes },
  demo "92-tyranny" "Der Gegenstand ist der Ausschluß jeder Gewalt- und Willkürherrschaft." { base with noTyranny := .yes },
  demo "92-no-principle" "Der Gegenstand ist kein Verfassungsgrundsatz." base,
  demo "92-efforts-existence" "Die Träger arbeiten darauf hin, den Bestand der Bundesrepublik zu beeinträchtigen." { efforts with existenceHarmed := .yes },
  demo "92-efforts-external" "Die Träger arbeiten darauf hin, die äußere Sicherheit zu beeinträchtigen." { efforts with threatensExternal := .yes },
  demo "92-efforts-internal" "Die Träger arbeiten darauf hin, die innere Sicherheit zu beeinträchtigen." { efforts with threatensInternal := .yes },
  demo "92-efforts-principle" "Die Träger arbeiten darauf hin, einen Verfassungsgrundsatz zu untergraben." { efforts with attacksPrinciple := .yes, principleAtStake := .yes },
  demo "92-no-efforts" "Die Träger arbeiten nicht darauf hin, die Sicherheit zu beeinträchtigen." { base with threatensExternal := .yes },
  demo "92-no-principle-attack" "Die Träger greifen keinen Verfassungsgrundsatz an." { efforts with principleAtStake := .yes },
  demo "92a-side" "Der Täter wird wegen einer Straftat dieses Abschnitts zu sieben Monaten Freiheitsstrafe verurteilt." side,
  demo "92a-short" "Die Freiheitsstrafe beträgt weniger als sechs Monate." { side with sentence6 := .no },
  demo "92a-other" "Die Verurteilung betrifft keine Straftat dieses Abschnitts." { side with sectionOffence := .no },
  demo "92b-used" "Der Täter gebrauchte den Gegenstand zur Begehung der Tat." seizure,
  demo "92b-produced" "Der Gegenstand ist durch die Tat hervorgebracht worden." { base with sectionOffence := .yes, produced := .yes },
  demo "92b-destined" "Der Gegenstand war zur Vorbereitung der Tat bestimmt." { base with sectionOffence := .yes, destined := .yes },
  demo "92b-related" "Der Gegenstand ist Bezugsobjekt einer Tat nach § 86a." { base with sectionOffence := .yes, relatesToListed := .yes },
  demo "92b-third" "Der Gegenstand gehört einem Dritten." { seizure with thirdParty := .yes },
  demo "92b-no-link" "Der Gegenstand hat keine Beziehung zur Tat." { base with sectionOffence := .yes },
  demo "92b-no-offence" "Es wurde keine Straftat dieses Abschnitts begangen." { seizure with sectionOffence := .no },
  demo "93-secret" "Eine nur wenigen zugängliche Tatsache muss vor einer fremden Macht geheimgehalten werden." secret,
  demo "93-open" "Die Tatsache ist allgemein zugänglich." { secret with restrictedCircle := .no },
  demo "93-no-need" "Die Geheimhaltung ist zur Abwehr eines schweren Nachteils nicht erforderlich." { secret with mustBeSecret := .no },
  demo "93-no-fact" "Es fehlt eine Tatsache, ein Gegenstand oder eine Erkenntnis." { secret with factOrObject := .no },
  demo "93-order" "Die Tatsache verstößt gegen die freiheitliche demokratische Grundordnung." { secret with violatesOrder := .yes },
  demo "93-arms" "Die Tatsache verstößt unter Geheimhaltung gegenüber den Vertragspartnern gegen Rüstungsbeschränkungen." { secret with violatesArms := .yes, hiddenFromPartners := .yes },
  demo "93-arms-known" "Der Verstoß gegen Rüstungsbeschränkungen ist den Vertragspartnern bekannt." { secret with violatesArms := .yes },
  demo "94-foreign" "Der Täter teilt einer fremden Macht ein Staatsgeheimnis mit, um die Bundesrepublik zu benachteiligen." treason,
  demo "94-public" "Der Täter macht ein Staatsgeheimnis öffentlich bekannt, um eine fremde Macht zu begünstigen." publicTreason,
  demo "94-no-secret" "Die mitgeteilte Tatsache ist kein Staatsgeheimnis." { treason with mustBeSecret := .no },
  demo "94-illegal" "Die mitgeteilte Tatsache verstößt gegen die freiheitliche demokratische Grundordnung." { treason with violatesOrder := .yes },
  demo "94-no-disclosure" "Der Täter gibt das Geheimnis nicht weiter." { treason with tellsForeign := .no },
  demo "94-no-purpose" "Dem Täter fehlt die Absicht zu benachteiligen oder zu begünstigen." { treason with toDisadvantage := .no },
  demo "94-no-danger" "Es entsteht keine Gefahr eines schweren Nachteils." { treason with danger := .no },
  demo "94-no-intent" "Der Täter handelt nicht vorsätzlich." { treason with intent := .no },
  demo "94-severe" "Der Täter begeht den Landesverrat in einem besonders schweren Fall." { treason with especiallySevere := .yes },
  demo "94-abuse" "Der Täter missbraucht seine verantwortliche Stellung als Geheimnisträger." { treason with abuses := .yes },
  demo "94-gravest" "Die Tat bringt die Gefahr eines besonders schweren Nachteils." { treason with gravestDanger := .yes },
  demo "94-abuse-no-treason" "Der Täter missbraucht eine Stellung, verrät aber nichts." { treason with abuses := .yes, danger := .no },
  demo "95-reveal" "Der Täter lässt ein amtlich geheimgehaltenes Staatsgeheimnis an einen Unbefugten gelangen." reveal,
  demo "95-not-official" "Das Geheimnis wird nicht amtlich geheimgehalten." { reveal with officialSecret := .no },
  demo "95-no-reach" "Das Geheimnis gelangt nicht an einen Unbefugten." { reveal with letsReach := .no },
  demo "95-no-danger" "Es entsteht keine Gefahr eines schweren Nachteils." { reveal with danger := .no },
  demo "95-treason-instead" "Die Tat ist bereits als Landesverrat strafbar." { reveal with tellsForeign := .yes, toDisadvantage := .yes },
  demo "95-attempt" "Der Täter setzt zum Offenbaren an, die Gefahr tritt nicht ein." { reveal with danger := .no, beginsDirectly := .yes },
  demo "95-severe" "Das Offenbaren ist ein besonders schwerer Fall." { reveal with especiallySevere := .yes },
  demo "95-abuse" "Der Täter missbraucht beim Offenbaren seine verantwortliche Stellung." { reveal with abuses := .yes },
  demo "96-spy" "Der Täter verschafft sich ein Staatsgeheimnis, um es zu verraten." spy,
  demo "96-no-purpose" "Der Täter verschafft sich das Geheimnis ohne Verratsabsicht." { spy with toBetray := .no },
  demo "96-no-obtaining" "Der Täter verschafft sich das Geheimnis nicht." { spy with obtains := .no },
  demo "96-scout" "Der Täter verschafft sich ein amtlich geheimgehaltenes Staatsgeheimnis, um es zu offenbaren." scout,
  demo "96-not-official" "Das Geheimnis wird nicht amtlich geheimgehalten." { scout with officialSecret := .no },
  demo "96-no-reveal" "Der Täter will das Geheimnis nicht offenbaren." { scout with toReveal := .no },
  demo "96-attempt" "Der Täter setzt zum Verschaffen unmittelbar an." { scout with obtains := .no, beginsDirectly := .yes },
  demo "97-careless" "Der Täter lässt ein amtlich geheimgehaltenes Staatsgeheimnis gelangen und gefährdet dadurch fahrlässig die Sicherheit." careless,
  demo "97-no-danger" "Die Gefahr wird nicht verursacht." { careless with negligentDanger := .no },
  demo "97-not-official" "Das Geheimnis wird nicht amtlich geheimgehalten." { careless with officialSecret := .no },
  demo "97-keeper" "Der Geheimnisträger lässt das Geheimnis leichtfertig gelangen." keeper,
  demo "97-no-office" "Das Geheimnis war dem Täter nicht kraft Amtes zugänglich." { keeper with byOffice := .no },
  demo "97-not-gross" "Der Täter handelt nicht leichtfertig." { keeper with grossNegligence := .no },
  demo "97-authorised" "Die Bundesregierung hat die Ermächtigung zur Verfolgung erteilt." { keeper with authorised := .yes },
  demo "97a-leak" "Der Täter teilt einer fremden Macht ein illegales Geheimnis mit." illegalLeak,
  demo "97a-legal" "Das mitgeteilte Geheimnis ist ein Staatsgeheimnis." { illegalLeak with violatesOrder := .no },
  demo "97a-no-foreign" "Das Geheimnis wird nicht an eine fremde Macht mitgeteilt." { illegalLeak with tellsForeign := .no },
  demo "97a-no-danger" "Es entsteht keine Gefahr." { illegalLeak with danger := .no },
  demo "97a-buy" "Der Täter verschafft sich ein illegales Geheimnis, um es einer fremden Macht mitzuteilen." illegalBuy,
  demo "97a-no-plan" "Der Täter will das Geheimnis nicht weitergeben." { illegalBuy with toTellForeign := .no },
  demo "97b-careless-mistake" "Der Täter irrt über die Illegalität, der Irrtum ist nicht vorzuwerfen, er handelt aber ohne Abhilfeabsicht." mistaken,
  demo "97b-blamable" "Der Irrtum ist dem Täter vorzuwerfen." { excused with blamable := .yes },
  demo "97b-excused" "Der Täter wollte den vermeintlichen Verstoß abstellen, handelte angemessen und rief zuvor einen Abgeordneten an." excused,
  demo "97b-no-counter" "Der Täter wollte dem vermeintlichen Verstoß nicht entgegenwirken." { excused with counters := .no },
  demo "97b-inappropriate" "Die Tat war kein angemessenes Mittel." { excused with appropriate := .no },
  demo "97b-no-member" "Der Täter rief zuvor kein Mitglied des Bundestages an." { excused with appealedMember := .no },
  demo "97b-exception" "Trotz fehlender Anrufung liegt ein Ausnahmefall vor." { excused with appealedMember := .no, exception := .yes },
  demo "97b-no-mistake" "Der Täter irrt nicht." { excused with mistaken := .no },
  demo "97b-official" "Der Amtsträger rief seinen Dienstvorgesetzten nicht an." official,
  demo "97b-soldier" "Der Soldat rief seinen Disziplinarvorgesetzten nicht an." { official with official := .no, soldier := .yes },
  demo "97b-superior-asked" "Der Amtsträger hat zuvor seinen Dienstvorgesetzten angerufen." { official with appealedSuperior := .yes },
  demo "97b-not-entrusted" "Das Geheimnis war dem Täter nicht dienstlich anvertraut." { official with entrusted := .no },
  demo "97b-duty-bound" "Ein besonders Verpflichteter rief seinen Vorgesetzten nicht an." { official with official := .no, dutyBound := .yes },
  demo "97b-353b" "Ein nach § 353b Abs. 2 Verpflichteter rief seinen Vorgesetzten nicht an." { official with official := .no, bound353b := .yes },
  demo "97b-no-status" "Der Täter ist weder Amtsträger noch Soldat noch besonders verpflichtet." { official with official := .no }
]

end Examples

def package : Package := ⟨"state-protection-three",
  "Begriffe, Nebenfolgen und Einziehung sowie Landesverrat und Gefährdung der äußeren Sicherheit nach §§ 91a bis 97b StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.StateProtectionThree
