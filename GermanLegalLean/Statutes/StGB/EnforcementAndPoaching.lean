import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.EnforcementAndPoaching

open BGB (Branch Package PackageCase)
open Mitigation (Range)

abbrev s288Source := "stgb.288.1.1.frustrating-enforcement"
abbrev s288ComplaintSource := "stgb.288.2.1.prosecution-on-complaint"
abbrev s289Source := "stgb.289.1.1.taking-from-holder"
abbrev s289AttemptSource := "stgb.289.2.1.attempt-punishable"
abbrev s289ComplaintSource := "stgb.289.3.1.prosecution-on-complaint"
abbrev s290Source := "stgb.290.1.unauthorised-use-by-pawnbroker"
abbrev s291ExploitSource := "stgb.291.1.1.exploiting-weakness"
abbrev s291Nr1Source := "stgb.291.1.1.1.housing-rental"
abbrev s291Nr2Source := "stgb.291.1.1.2.credit"
abbrev s291Nr3Source := "stgb.291.1.1.3.other-service"
abbrev s291Nr4Source := "stgb.291.1.1.4.brokerage"
abbrev s291MainSource := "stgb.291.1.1.disproportion-and-penalty"
abbrev s291MultiSource := "stgb.291.1.2.several-participants"
abbrev s291SevereSource := "stgb.291.2.1.especially-serious-case"
abbrev s291RuleSource := "stgb.291.2.2.regular-examples"
abbrev s291R1Source := "stgb.291.2.2.1.economic-hardship"
abbrev s291R2Source := "stgb.291.2.2.2.commercial"
abbrev s291R3Source := "stgb.291.2.2.3.bill-of-exchange"
abbrev s292PreSource := "stgb.292.1.1.violating-hunting-right"
abbrev s292Nr1Source := "stgb.292.1.1.1.pursuing-game"
abbrev s292Nr2Source := "stgb.292.1.1.2.things-subject-to-hunting-right"
abbrev s292MainSource := "stgb.292.1.1.penalty-up-to-three-years"
abbrev s292SevereSource := "stgb.292.2.1.especially-serious-case"
abbrev s292RuleSource := "stgb.292.2.2.regular-examples"
abbrev s292R1Source := "stgb.292.2.2.1.commercial-or-habitual"
abbrev s292R2Source := "stgb.292.2.2.2.night-closed-season-snares"
abbrev s292R3Source := "stgb.292.2.2.3.armed-group"
abbrev s292ExemptSource := "stgb.292.3.1.authorised-hunters-pacified-land"
abbrev s293PreSource := "stgb.293.1.violating-fishing-right"
abbrev s293Nr1Source := "stgb.293.1.1.fishing"
abbrev s293Nr2Source := "stgb.293.1.2.things-subject-to-fishing-right"
abbrev s293MainSource := "stgb.293.1.penalty-up-to-two-years"

/-- § 290: Freiheitsstrafe bis ein Jahr oder Geldstrafe. -/
def upToOneYear : Range := { maxMonths := 12, fineMaxRates := some 360 }
/-- §§ 288, 293: bis zwei Jahre oder Geldstrafe. -/
def upToTwoYears : Range := { maxMonths := 24, fineMaxRates := some 360 }
/-- §§ 289, 291 Abs. 1, 292 Abs. 1: bis drei Jahre oder Geldstrafe. -/
def upToThreeYears : Range := { maxMonths := 36, fineMaxRates := some 360 }
/-- § 291 Abs. 2 Satz 1: sechs Monate bis zehn Jahre. -/
def usurySevereRange : Range := { minMonths := 6, maxMonths := 120 }
/-- § 292 Abs. 2 Satz 1: drei Monate bis fünf Jahre. -/
def poachingSevereRange : Range := { minMonths := 3, maxMonths := 60 }

structure Act where
  actor : String
  intent : Evidence := .yes
  -- § 288
  threatened : Evidence := .no
  frustrationIntent : Evidence := .no
  sold : Evidence := .no
  hidden : Evidence := .no
  complaint : Evidence := .no
  -- § 289, § 290
  movable : Evidence := .no
  ownThing : Evidence := .no
  foreignForOwner : Evidence := .no
  usufructuary : Evidence := .no
  pledgee : Evidence := .no
  useRight : Evidence := .no
  retentionRight : Evidence := .no
  takenAway : Evidence := .no
  unlawfulIntent : Evidence := .no
  attempted : Evidence := .no
  publicPawnbroker : Evidence := .no
  pledgedItem : Evidence := .no
  usedUnauthorised : Evidence := .no
  -- § 291
  plight : Evidence := .no
  inexperience : Evidence := .no
  lackJudgment : Evidence := .no
  weakWill : Evidence := .no
  exploited : Evidence := .no
  housing : Evidence := .no
  credit : Evidence := .no
  otherService : Evidence := .no
  brokerage : Evidence := .no
  promised : Evidence := .no
  /-- Auffälliges Missverhältnis: Eingabe, keine Berechnung. -/
  disproportion : Evidence := .no
  several : Evidence := .no
  overallDisproportion : Evidence := .no
  exploitsExcess : Evidence := .no
  hardship : Evidence := .no
  commercial : Evidence := .no
  bill : Evidence := .no
  severe : Evidence := .no
  -- §§ 292, 293
  foreignRight : Evidence := .no
  pursues : Evidence := .no
  caught : Evidence := .no
  shot : Evidence := .no
  appropriatedGame : Evidence := .no
  rightThing : Evidence := .no
  thingTaken : Evidence := .no
  thingDamaged : Evidence := .no
  thingDestroyed : Evidence := .no
  habitual : Evidence := .no
  night : Evidence := .no
  closedSeason : Evidence := .no
  snares : Evidence := .no
  unsporting : Evidence := .no
  participants : Nat := 1
  armedAll : Evidence := .no
  jointly : Evidence := .no
  authorised : Evidence := .no
  pacified : Evidence := .no
  foreignFishing : Evidence := .no
  fishes : Evidence := .no
  deriving Repr

-- § 288
def Act.frustration (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s288Source],
  .fact "Dem Täter droht eine Zwangsvollstreckung" h.threatened [s288Source],
  .fact "Absicht, die Befriedigung des Gläubigers zu vereiteln" h.frustrationIntent [s288Source],
  .any [.fact "Veräußern von Vermögensbestandteilen" h.sold [s288Source],
        .fact "Beiseiteschaffen von Vermögensbestandteilen" h.hidden [s288Source]]]

def Act.frustrationProsecutable (h : Act) : Guard := .all [
  h.frustration, .fact "Strafantrag gestellt" h.complaint [s288ComplaintSource]]

-- § 289
def Act.pledgeCore (h : Act) (act : Guard) (src : String) : Guard := .all [
  .fact "Vorsatz" h.intent [src],
  .fact "Bewegliche Sache" h.movable [src],
  .any [.fact "Eigene Sache" h.ownThing [src],
        .fact "Fremde Sache zugunsten des Eigentümers" h.foreignForOwner [src]],
  .any [.fact "Dem Nutznießer" h.usufructuary [src],
        .fact "Dem Pfandgläubiger" h.pledgee [src],
        .fact "Dem Inhaber eines Gebrauchsrechts" h.useRight [src],
        .fact "Dem Inhaber eines Zurückbehaltungsrechts" h.retentionRight [src]],
  act,
  .fact "Rechtswidrige Absicht" h.unlawfulIntent [src]]

def Act.pledgeTaking (h : Act) : Guard :=
  h.pledgeCore (.fact "Wegnahme" h.takenAway [s289Source]) s289Source

def Act.pledgeAttempt (h : Act) : Guard :=
  h.pledgeCore (.fact "Unmittelbares Ansetzen zur Wegnahme" h.attempted [s289AttemptSource]) s289AttemptSource

def Act.pledgeProsecutable (h : Act) : Guard := .all [
  .any [h.pledgeTaking, h.pledgeAttempt],
  .fact "Strafantrag gestellt" h.complaint [s289ComplaintSource]]

-- § 290
def Act.pawnbroker (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s290Source],
  .fact "Der Täter ist öffentlicher Pfandleiher" h.publicPawnbroker [s290Source],
  .fact "Der Gegenstand ist von ihm in Pfand genommen" h.pledgedItem [s290Source],
  .fact "Unbefugter Gebrauch" h.usedUnauthorised [s290Source]]

-- § 291
def Act.weakness (h : Act) (src : String) : Guard := .any [
  .fact "Zwangslage" h.plight [src],
  .fact "Unerfahrenheit" h.inexperience [src],
  .fact "Mangel an Urteilsvermögen" h.lackJudgment [src],
  .fact "Erhebliche Willensschwäche" h.weakWill [src]]

def Act.exploitation (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s291ExploitSource],
  h.weakness s291ExploitSource,
  .fact "Der Täter beutet diese Schwäche aus" h.exploited [s291ExploitSource]]

def Act.rental (h : Act) : Guard :=
  .fact "Vermietung von Räumen zum Wohnen oder damit verbundene Nebenleistungen" h.housing [s291Nr1Source]
def Act.creditPerformance (h : Act) : Guard := .fact "Gewährung eines Kredits" h.credit [s291Nr2Source]
def Act.otherPerformance (h : Act) : Guard := .fact "Sonstige Leistung" h.otherService [s291Nr3Source]
def Act.brokering (h : Act) : Guard :=
  .fact "Vermittlung einer der vorbezeichneten Leistungen" h.brokerage [s291Nr4Source]
def Act.performance (h : Act) : Guard := .any [h.rental, h.creditPerformance, h.otherPerformance, h.brokering]

def Act.usuryVia (h : Act) (nr : Guard) : Guard := .all [
  h.exploitation, nr,
  .fact "Vermögensvorteile werden versprochen oder gewährt" h.promised [s291MainSource],
  .fact "Auffälliges Missverhältnis zu Leistung oder Vermittlung" h.disproportion [s291MainSource]]

def Act.usury (h : Act) : Guard := h.usuryVia h.performance

def Act.multiParticipants (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s291MultiSource],
  .fact "Mehrere Personen wirken als Leistende, Vermittler oder anders mit" h.several [s291MultiSource],
  .fact "Auffälliges Missverhältnis zwischen sämtlichen Vermögensvorteilen und Gegenleistungen" h.overallDisproportion [s291MultiSource],
  h.weakness s291MultiSource,
  .fact "Ausnutzen zur Erzielung eines übermäßigen Vermögensvorteils" h.exploitsExcess [s291MultiSource]]

def Act.usuryAny (h : Act) : Guard := .any [h.usury, h.multiParticipants]

def Act.usurySevere (h : Act) : Guard := .all [
  h.usuryAny, .fact "Besonders schwerer Fall" h.severe [s291SevereSource]]

def Act.hardshipExample (h : Act) : Guard := .all [
  h.usuryAny, .fact "Der andere wird in wirtschaftliche Not gebracht" h.hardship [s291R1Source]]
def Act.commercialExample (h : Act) : Guard := .all [
  h.usuryAny, .fact "Gewerbsmäßige Begehung" h.commercial [s291R2Source]]
def Act.billExample (h : Act) : Guard := .all [
  h.usuryAny, .fact "Wucherische Vermögensvorteile werden durch Wechsel versprochen" h.bill [s291R3Source]]
def Act.usuryRule (h : Act) : Guard := .any [h.hardshipExample, h.commercialExample, h.billExample]

def Act.range291 (h : Act) : Range :=
  if h.severe == .yes then usurySevereRange else upToThreeYears

-- § 292
def Act.foreignHunt (h : Act) (src : String) : Guard :=
  .fact "Verletzung fremden Jagdrechts oder Jagdausübungsrechts" h.foreignRight [src]

def Act.exempt (h : Act) : Guard := .all [
  .fact "Der Täter ist im Jagdbezirk zur Ausübung der Jagd befugt" h.authorised [s292ExemptSource],
  .fact "Betroffen sind nach § 6a BJagdG befriedete Grundflächen dieses Jagdbezirks" h.pacified [s292ExemptSource]]

def Act.huntPreamble (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s292PreSource], h.foreignHunt s292PreSource, .neg h.exempt]

def Act.game (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s292Nr1Source], h.foreignHunt s292Nr1Source,
  .any [.fact "Dem Wild nachstellen" h.pursues [s292Nr1Source],
        .fact "Wild fangen" h.caught [s292Nr1Source],
        .fact "Wild erlegen" h.shot [s292Nr1Source],
        .fact "Wild sich oder einem Dritten zueignen" h.appropriatedGame [s292Nr1Source]],
  .neg h.exempt]

def Act.huntThing (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s292Nr2Source], h.foreignHunt s292Nr2Source,
  .fact "Die Sache unterliegt dem Jagdrecht" h.rightThing [s292Nr2Source],
  .any [.fact "Zueignen" h.thingTaken [s292Nr2Source],
        .fact "Beschädigen" h.thingDamaged [s292Nr2Source],
        .fact "Zerstören" h.thingDestroyed [s292Nr2Source]],
  .neg h.exempt]

def Act.hunting (h : Act) : Guard := .any [h.game, h.huntThing]

def Act.huntingSevere (h : Act) : Guard := .all [
  h.hunting, .fact "Besonders schwerer Fall" h.severe [s292SevereSource]]

def Act.commercialHunt (h : Act) : Guard := .all [
  h.hunting, .any [.fact "Gewerbsmäßig" h.commercial [s292R1Source],
                   .fact "Gewohnheitsmäßig" h.habitual [s292R1Source]]]
def Act.unsportingHunt (h : Act) : Guard := .all [
  h.hunting, .any [.fact "Zur Nachtzeit" h.night [s292R2Source],
                   .fact "In der Schonzeit" h.closedSeason [s292R2Source],
                   .fact "Unter Anwendung von Schlingen" h.snares [s292R2Source],
                   .fact "In anderer nicht weidmännischer Weise" h.unsporting [s292R2Source]]]
def Act.armedGroupHunt (h : Act) : Guard := .all [
  h.hunting,
  .check "Mehrere Beteiligte" (decide (h.participants ≥ 2)),
  .fact "Alle Beteiligten sind mit Schußwaffen ausgerüstet" h.armedAll [s292R3Source],
  .fact "Gemeinschaftliche Begehung" h.jointly [s292R3Source]]
def Act.huntingRule (h : Act) : Guard := .any [h.commercialHunt, h.unsportingHunt, h.armedGroupHunt]

def Act.range292 (h : Act) : Range :=
  if h.severe == .yes then poachingSevereRange else upToThreeYears

-- § 293
def Act.foreignFish (h : Act) (src : String) : Guard :=
  .fact "Verletzung fremden Fischereirechts oder Fischereiausübungsrechts" h.foreignFishing [src]

def Act.fishingPreamble (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s293PreSource], h.foreignFish s293PreSource]

def Act.fishing (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s293Nr1Source], h.foreignFish s293Nr1Source,
  .fact "Fischen" h.fishes [s293Nr1Source]]

def Act.fishingThing (h : Act) : Guard := .all [
  .fact "Vorsatz" h.intent [s293Nr2Source], h.foreignFish s293Nr2Source,
  .fact "Die Sache unterliegt dem Fischereirecht" h.rightThing [s293Nr2Source],
  .any [.fact "Zueignen" h.thingTaken [s293Nr2Source],
        .fact "Beschädigen" h.thingDamaged [s293Nr2Source],
        .fact "Zerstören" h.thingDestroyed [s293Nr2Source]]]

def Act.fishPoaching (h : Act) : Guard := .any [h.fishing, h.fishingThing]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  [b "stgb-288-1" s288Source s!"Vereiteln der Zwangsvollstreckung: {upToTwoYears.text}" h.frustration,
   b "stgb-288-2" s288ComplaintSource "Die Tat ist verfolgbar (Strafantrag gestellt)" h.frustrationProsecutable,
   b "stgb-289-1" s289Source s!"Pfandkehr: {upToThreeYears.text}" h.pledgeTaking,
   b "stgb-289-2" s289AttemptSource "Der Versuch der Pfandkehr ist strafbar" h.pledgeAttempt,
   b "stgb-289-3" s289ComplaintSource "Die Pfandkehr ist verfolgbar (Strafantrag gestellt)" h.pledgeProsecutable,
   b "stgb-290-1" s290Source s!"Unbefugter Gebrauch von Pfandsachen: {upToOneYear.text}" h.pawnbroker,
   b "stgb-291-1-1-exploit" s291ExploitSource "Ausbeuten einer Zwangslage oder sonstigen Schwäche" h.exploitation,
   b "stgb-291-1-1-nr1" s291Nr1Source s!"Mietwucher: {upToThreeYears.text}" (h.usuryVia h.rental),
   b "stgb-291-1-1-nr2" s291Nr2Source s!"Kreditwucher: {upToThreeYears.text}" (h.usuryVia h.creditPerformance),
   b "stgb-291-1-1-nr3" s291Nr3Source s!"Leistungswucher: {upToThreeYears.text}" (h.usuryVia h.otherPerformance),
   b "stgb-291-1-1-nr4" s291Nr4Source s!"Vermittlungswucher: {upToThreeYears.text}" (h.usuryVia h.brokering),
   b "stgb-291-1-1-main" s291MainSource s!"Wucher: {upToThreeYears.text}" h.usury,
   b "stgb-291-1-2-several" s291MultiSource s!"Wucher bei Zusammenwirken mehrerer: {upToThreeYears.text}" h.multiParticipants,
   b "stgb-291-2-1-severe" s291SevereSource s!"Wucher, besonders schwerer Fall: {usurySevereRange.text}" h.usurySevere,
   b "stgb-291-2-2-rule" s291RuleSource "Regelfall des besonders schweren Falles" h.usuryRule,
   b "stgb-291-2-2-1-hardship" s291R1Source "Regelbeispiel: wirtschaftliche Not" h.hardshipExample,
   b "stgb-291-2-2-2-commercial" s291R2Source "Regelbeispiel: gewerbsmäßig" h.commercialExample,
   b "stgb-291-2-2-3-bill" s291R3Source "Regelbeispiel: Wechsel" h.billExample,
   b "stgb-292-1-1-pre" s292PreSource "Verletzung fremden Jagdrechts ohne Befugnis" h.huntPreamble,
   b "stgb-292-1-1-nr1" s292Nr1Source s!"Jagdwilderei am Wild: {upToThreeYears.text}" h.game,
   b "stgb-292-1-1-nr2" s292Nr2Source s!"Jagdwilderei an jagdrechtlichen Sachen: {upToThreeYears.text}" h.huntThing,
   b "stgb-292-1-1-main" s292MainSource s!"Jagdwilderei: {upToThreeYears.text}" h.hunting,
   b "stgb-292-2-1-severe" s292SevereSource s!"Jagdwilderei, besonders schwerer Fall: {poachingSevereRange.text}" h.huntingSevere,
   b "stgb-292-2-2-rule" s292RuleSource "Regelfall des besonders schweren Falles" h.huntingRule,
   b "stgb-292-2-2-1-commercial" s292R1Source "Regelbeispiel: gewerbs- oder gewohnheitsmäßig" h.commercialHunt,
   b "stgb-292-2-2-2-unsporting" s292R2Source "Regelbeispiel: Nachtzeit, Schonzeit, Schlingen, nicht weidmännisch" h.unsportingHunt,
   b "stgb-292-2-2-3-armed" s292R3Source "Regelbeispiel: bewaffnete Gruppe" h.armedGroupHunt,
   b "stgb-292-3-exempt" s292ExemptSource "Die Absätze 1 und 2 gelten nicht für den befugten Jagdausübenden auf befriedeten Flächen" h.exempt,
   b "stgb-293-pre" s293PreSource "Verletzung fremden Fischereirechts" h.fishingPreamble,
   b "stgb-293-1-fishing" s293Nr1Source s!"Fischwilderei durch Fischen: {upToTwoYears.text}" h.fishing,
   b "stgb-293-2-thing" s293Nr2Source s!"Fischwilderei an fischereirechtlichen Sachen: {upToTwoYears.text}" h.fishingThing,
   b "stgb-293-main" s293MainSource s!"Fischwilderei: {upToTwoYears.text}" h.fishPoaching]

namespace Examples

def debtor : Act := { actor := "Karl Berg", threatened := .yes, frustrationIntent := .yes, sold := .yes, complaint := .yes }
def pledgeThief : Act :=
  { actor := "Tim Roth", movable := .yes, ownThing := .yes, pledgee := .yes, takenAway := .yes, unlawfulIntent := .yes, complaint := .yes }
def pawnbroker : Act := { actor := "Hans Pohl", publicPawnbroker := .yes, pledgedItem := .yes, usedUnauthorised := .yes }
def usurer : Act :=
  { actor := "Dora Kunz", plight := .yes, exploited := .yes, housing := .yes, promised := .yes, disproportion := .yes }
def poacher : Act := { actor := "Uwe Falk", foreignRight := .yes, shot := .yes }
def angler : Act := { actor := "Nils Ahl", foreignFishing := .yes, fishes := .yes }

theorem frustration_needs_threat_intent_and_complaint :
    debtor.frustration.established ∧ debtor.frustrationProsecutable.established ∧
    ({ debtor with threatened := .no } : Act).frustration.established false ∧
    ({ debtor with frustrationIntent := .no } : Act).frustration.established false ∧
    ({ debtor with sold := .no } : Act).frustration.established false ∧
    ({ debtor with sold := .no, hidden := .yes } : Act).frustration.established ∧
    ({ debtor with complaint := .no } : Act).frustrationProsecutable.established false := by decide +kernel

theorem pledge_taking_needs_holder_and_unlawful_intent :
    pledgeThief.pledgeTaking.established ∧ pledgeThief.pledgeProsecutable.established ∧
    ({ pledgeThief with pledgee := .no } : Act).pledgeTaking.established false ∧
    ({ pledgeThief with pledgee := .no, retentionRight := .yes, ownThing := .no, foreignForOwner := .yes } : Act).pledgeTaking.established ∧
    ({ pledgeThief with unlawfulIntent := .no } : Act).pledgeTaking.established false ∧
    ({ pledgeThief with movable := .no } : Act).pledgeTaking.established false ∧
    ({ pledgeThief with takenAway := .no, attempted := .yes } : Act).pledgeAttempt.established ∧
    ({ pledgeThief with takenAway := .no, attempted := .yes } : Act).pledgeProsecutable.established ∧
    ({ pledgeThief with complaint := .no } : Act).pledgeProsecutable.established false := by decide +kernel

theorem pawnbroker_must_be_public_and_unauthorised :
    pawnbroker.pawnbroker.established ∧
    ({ pawnbroker with publicPawnbroker := .no } : Act).pawnbroker.established false ∧
    ({ pawnbroker with usedUnauthorised := .no } : Act).pawnbroker.established false ∧
    ({ pawnbroker with pledgedItem := .no } : Act).pawnbroker.established false := by decide +kernel

theorem usury_needs_exploitation_and_disproportion :
    usurer.usury.established ∧ usurer.usuryAny.established ∧
    ({ usurer with plight := .no, weakWill := .yes } : Act).usury.established ∧
    ({ usurer with plight := .no } : Act).usury.established false ∧
    ({ usurer with disproportion := .no } : Act).usury.established false ∧
    ({ usurer with exploited := .no } : Act).usury.established false ∧
    ({ usurer with housing := .no } : Act).usury.established false ∧
    ({ usurer with housing := .no, brokerage := .yes } : Act).usury.established ∧
    ({ usurer with promised := .no } : Act).usury.established false ∧
    ({ usurer with disproportion := .no, several := .yes, overallDisproportion := .yes, exploitsExcess := .yes } : Act).multiParticipants.established ∧
    ({ usurer with several := .yes, exploitsExcess := .yes } : Act).multiParticipants.established false := by decide +kernel

theorem usury_rule_examples_need_offence_and_range :
    ({ usurer with hardship := .yes } : Act).hardshipExample.established ∧
    ({ usurer with commercial := .yes } : Act).usuryRule.established ∧
    ({ usurer with bill := .yes } : Act).billExample.established ∧
    ({ usurer with disproportion := .no, hardship := .yes } : Act).hardshipExample.established false ∧
    usurer.usuryRule.established false ∧
    ({ usurer with severe := .yes } : Act).usurySevere.established ∧
    ({ usurer with disproportion := .no, severe := .yes } : Act).usurySevere.established false ∧
    usurer.range291 = upToThreeYears ∧
    ({ usurer with severe := .yes } : Act).range291 = usurySevereRange := by decide +kernel

theorem hunting_needs_foreign_right_and_no_exemption :
    poacher.hunting.established ∧ poacher.huntPreamble.established ∧
    ({ poacher with foreignRight := .no } : Act).hunting.established false ∧
    ({ poacher with shot := .no } : Act).game.established false ∧
    ({ poacher with shot := .no, rightThing := .yes, thingDestroyed := .yes } : Act).huntThing.established ∧
    ({ poacher with authorised := .yes, pacified := .yes } : Act).exempt.established ∧
    ({ poacher with authorised := .yes, pacified := .yes } : Act).hunting.established false ∧
    ({ poacher with authorised := .yes } : Act).hunting.established := by decide +kernel

theorem hunting_rule_examples :
    ({ poacher with night := .yes } : Act).unsportingHunt.established ∧
    ({ poacher with habitual := .yes } : Act).commercialHunt.established ∧
    ({ poacher with participants := 3, armedAll := .yes, jointly := .yes } : Act).armedGroupHunt.established ∧
    ({ poacher with participants := 1, armedAll := .yes, jointly := .yes } : Act).armedGroupHunt.established false ∧
    ({ poacher with participants := 3, armedAll := .yes } : Act).armedGroupHunt.established false ∧
    ({ poacher with foreignRight := .no, night := .yes } : Act).unsportingHunt.established false ∧
    ({ poacher with severe := .yes } : Act).huntingSevere.established ∧
    poacher.range292 = upToThreeYears ∧
    ({ poacher with severe := .yes } : Act).range292 = poachingSevereRange := by decide +kernel

theorem fishing_needs_foreign_right :
    angler.fishPoaching.established ∧ angler.fishingPreamble.established ∧
    ({ angler with foreignFishing := .no } : Act).fishPoaching.established false ∧
    ({ angler with fishes := .no } : Act).fishPoaching.established false ∧
    ({ angler with fishes := .no, rightThing := .yes, thingDamaged := .yes } : Act).fishingThing.established ∧
    ({ angler with fishes := .no, thingDamaged := .yes } : Act).fishingThing.established false := by decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz, Zwangsvollstreckung, Berechtigung, Ausbeutungsmerkmale, Missverhältnis, Jagd- und Fischereirecht, Tatmittel und Antrag sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "288-debtor" "Der Schuldner verkauft kurz vor der Pfändung sein Auto an einen Bekannten, um den Gläubiger leerlaufen zu lassen; der Gläubiger stellt Strafantrag." debtor,
  demo "288-no-threat" "Der Schuldner verkauft sein Auto, ohne dass eine Zwangsvollstreckung droht." { debtor with threatened := .no },
  demo "288-no-complaint" "Der Gläubiger stellt keinen Strafantrag." { debtor with complaint := .no },
  demo "289-taking" "Der Schuldner nimmt seine eigene gepfändete Uhr dem Pfandgläubiger heimlich wieder weg; der Pfandgläubiger stellt Antrag." pledgeThief,
  demo "289-attempt" "Der Schuldner dringt in das Pfandlager ein, wird aber vor der Wegnahme gestellt." { pledgeThief with takenAway := .no, attempted := .yes },
  demo "289-no-holder" "Der Eigentümer nimmt die Sache jemandem weg, der kein Pfand- oder Zurückbehaltungsrecht hat." { pledgeThief with pledgee := .no },
  demo "289-no-complaint" "Der Pfandgläubiger stellt keinen Strafantrag." { pledgeThief with complaint := .no },
  demo "290-pawnbroker" "Der öffentliche Pfandleiher fährt mit dem verpfändeten Motorrad selbst durch die Gegend." pawnbroker,
  demo "290-private" "Der Privatmann leiht sich einen verpfändeten Gegenstand zum eigenen Gebrauch aus." { pawnbroker with publicPawnbroker := .no },
  demo "291-housing" "Der Vermieter lässt sich von einem unerfahrenen Zuzügler eine weit überhöhte Miete versprechen." usurer,
  demo "291-credit" "Der Kreditgeber nutzt die Zwangslage des Kreditnehmers für einen auffällig überhöhten Zins aus." { usurer with housing := .no, credit := .yes },
  demo "291-service" "Der Handwerker verlangt in einer Notlage eine weit überzogene Vergütung für eine Reparatur." { usurer with housing := .no, otherService := .yes },
  demo "291-brokerage" "Der Makler lässt sich für die Vermittlung eine auffällig überhöhte Provision versprechen." { usurer with housing := .no, brokerage := .yes },
  demo "291-no-disproportion" "Die Miete ist hoch, steht aber in keinem auffälligen Missverhältnis zur Leistung." { usurer with disproportion := .no },
  demo "291-several" "Mehrere wirken zusammen; erst die Summe ihrer Vorteile steht in auffälligem Missverhältnis zu den Gegenleistungen." { usurer with disproportion := .no, several := .yes, overallDisproportion := .yes, exploitsExcess := .yes },
  demo "291-severe" "Der Wucherer bringt das Opfer durch die Tat in wirtschaftliche Not." { usurer with severe := .yes, hardship := .yes },
  demo "291-commercial" "Der Wucherer handelt gewerbsmäßig." { usurer with severe := .yes, commercial := .yes },
  demo "291-bill" "Der Wucherer lässt sich die Vorteile durch Wechsel versprechen." { usurer with severe := .yes, bill := .yes },
  demo "291-severe-no-offence" "Der Täter handelt gewerbsmäßig, doch es fehlt das auffällige Missverhältnis." { usurer with severe := .yes, commercial := .yes, disproportion := .no },
  demo "292-game" "Der Wilderer erlegt im fremden Revier einen Rehbock." poacher,
  demo "292-thing" "Der Wilderer eignet sich im fremden Revier einen Abwurf (Geweih) zu." { poacher with shot := .no, rightThing := .yes, thingTaken := .yes },
  demo "292-own-hunter-pacified" "Der Pächter erlegt auf einer befriedeten Fläche seines eigenen Jagdbezirks ein Wildschwein." { poacher with authorised := .yes, pacified := .yes },
  demo "292-no-right" "Der Jagdberechtigte erlegt Wild im eigenen Revier." { poacher with foreignRight := .no },
  demo "292-severe" "Der Täter wildert in der Nacht mit Schlingen." { poacher with severe := .yes, night := .yes, snares := .yes },
  demo "292-commercial" "Der Täter wildert gewerbsmäßig." { poacher with severe := .yes, commercial := .yes },
  demo "292-armed-group" "Drei bewaffnete Täter wildern gemeinschaftlich." { poacher with severe := .yes, participants := 3, armedAll := .yes, jointly := .yes },
  demo "292-lone-armed" "Ein einzelner bewaffneter Täter wildert; ein Regelbeispiel der Gruppe liegt nicht vor." { poacher with participants := 1, armedAll := .yes, jointly := .yes },
  demo "293-fishing" "Der Angler fischt ohne Erlaubnis im fremden Fischwasser." angler,
  demo "293-thing" "Der Täter zerstört im fremden Fischwasser eine ausgelegte Reuse." { angler with fishes := .no, rightThing := .yes, thingDestroyed := .yes },
  demo "293-no-right" "Der Fischereiberechtigte fischt im eigenen Gewässer." { angler with foreignFishing := .no }
]

end Examples

def package : Package := ⟨"enforcement-and-poaching","Vereiteln der Zwangsvollstreckung, Pfandkehr, Pfandleiher, Wucher, Jagd- und Fischwilderei nach §§ 288 bis 293 StGB",Examples.cases⟩

end GermanLegalLean.StGB.EnforcementAndPoaching
