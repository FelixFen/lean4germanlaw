import GermanLegalLean.Statutes.StGB.Mitigation

namespace GermanLegalLean.StGB.PublicDanger

open BGB (Branch Package PackageCase)
open Mitigation (Range discretionary)

-- § 307
abbrev s307a1 := "stgb.307.1.1.nuclear-explosion-undertaking"
abbrev s307a2 := "stgb.307.2.1.nuclear-explosion-negligent-danger"
abbrev s307a3 := "stgb.307.3.1.death-recklessly-caused"
abbrev s307a3n1 := "stgb.307.3.1.1.death-after-undertaking"
abbrev s307a3n2 := "stgb.307.3.1.2.death-after-negligent-danger"
abbrev s307a4 := "stgb.307.4.1.fully-negligent"
-- § 308
abbrev s308a1 := "stgb.308.1.1.explosion-endangering"
abbrev s308a2 := "stgb.308.2.1.severe-or-mass-harm"
abbrev s308a3 := "stgb.308.3.1.explosion-for-theft"
abbrev s308a4 := "stgb.308.4.1.death-recklessly-caused"
abbrev s308a5 := "stgb.308.5.1.less-serious-cases"
abbrev s308a6 := "stgb.308.6.1.negligent-danger"
abbrev s308a7 := "stgb.308.7.1.fully-negligent"
-- § 309
abbrev s309a1 := "stgb.309.1.1.radiation-with-harm-intent"
abbrev s309a2 := "stgb.309.2.1.unforeseeable-number"
abbrev s309a3 := "stgb.309.3.1.severe-or-mass-harm"
abbrev s309a4 := "stgb.309.4.1.death-recklessly-caused"
abbrev s309a5 := "stgb.309.5.1.less-serious-cases"
abbrev s309a6 := "stgb.309.6.1.radiation-against-things-intent"
abbrev s309a6n1 := "stgb.309.6.1.1.usability-of-thing"
abbrev s309a6n2 := "stgb.309.6.1.2.water-air-soil"
abbrev s309a6n3 := "stgb.309.6.1.3.animals-and-plants"
abbrev s309a6t := "stgb.309.6.1.exposure-and-penalty"
abbrev s309a6s2 := "stgb.309.6.2.attempt-punishable"
-- § 310
abbrev s310a1 := "stgb.310.1.1.preparation-intro"
abbrev s310n1 := "stgb.310.1.1.1.nuclear-or-mass-radiation"
abbrev s310n2 := "stgb.310.1.1.2.explosive-offence"
abbrev s310n3 := "stgb.310.1.1.3.radiation-against-persons"
abbrev s310n4 := "stgb.310.1.1.4.radiation-against-things"
abbrev s310t := "stgb.310.1.1.handling-and-penalty"
abbrev s310a2 := "stgb.310.2.1.less-serious-case"
abbrev s310a3 := "stgb.310.3.1.attempt-punishable"
-- § 311
abbrev s311a1 := "stgb.311.1.1.breach-of-administrative-duties"
abbrev s311n1 := "stgb.311.1.1.1.release-of-radiation"
abbrev s311n2 := "stgb.311.1.1.2.nuclear-fission"
abbrev s311t := "stgb.311.1.1.suitability-and-penalty"
abbrev s311a2 := "stgb.311.2.1.attempt-punishable"
abbrev s311a3 := "stgb.311.3.1.negligent-conduct"
abbrev s311a3n1 := "stgb.311.3.1.1.negligent-in-facility"
abbrev s311a3n2 := "stgb.311.3.1.2.gross-breach"
abbrev s311a3t := "stgb.311.3.1.negligent-penalty"
-- § 312
abbrev s312a1 := "stgb.312.1.1.faulty-nuclear-facility"
abbrev s312a2 := "stgb.312.2.1.attempt-punishable"
abbrev s312a3 := "stgb.312.3.1.severe-or-mass-harm"
abbrev s312a4 := "stgb.312.4.1.death-caused"
abbrev s312a5 := "stgb.312.5.1.less-serious-cases"
abbrev s312a6 := "stgb.312.6.1.negligent-conduct"
abbrev s312a6n1 := "stgb.312.6.1.1.negligent-danger"
abbrev s312a6n2 := "stgb.312.6.1.2.reckless-act-negligent-danger"
abbrev s312a6t := "stgb.312.6.1.negligent-penalty"
-- §§ 313, 314
abbrev s313a1 := "stgb.313.1.1.flooding"
abbrev s313a2 := "stgb.313.2.1.reference-to-explosion-rules"
abbrev s314a1 := "stgb.314.1.1.poisoning-intro"
abbrev s314n1 := "stgb.314.1.1.1.water-supply"
abbrev s314n2 := "stgb.314.1.1.2.goods-for-sale"
abbrev s314t := "stgb.314.1.1.poisoning-and-marketing"
abbrev s314a2 := "stgb.314.2.1.reference-to-explosion-rules"
-- § 314a
abbrev r1 := "stgb.314a.1.1.nuclear-active-repentance"
abbrev r2n1 := "stgb.314a.2.1.1.abandonment-or-averting"
abbrev r2n2 := "stgb.314a.2.1.2.averting-before-significant-damage"
abbrev r3n1 := "stgb.314a.3.1.1.no-punishment-negligent-offences"
abbrev r3n2 := "stgb.314a.3.1.2.no-punishment-preparation"
abbrev r4 := "stgb.314a.4.1.serious-effort"

/-- Mindeststrafe in Jahren; lebenslange Freiheitsstrafe steht daneben und ist hier nicht abgebildet. -/
def atLeast (years : Nat) : Range := { minMonths := years * 12 }
/-- Freiheitsstrafe von … bis … Monaten. -/
def span (lo hi : Nat) : Range := { minMonths := lo, maxMonths := hi }
/-- Freiheitsstrafe bis zu … Monaten oder Geldstrafe. -/
def upTo (months : Nat) : Range := { maxMonths := months, fineMaxRates := some 360 }

structure Act where
  actor : String
  intent : Evidence := .yes
  dangerIntent : Evidence := .yes
  dangerNegligent : Evidence := .no
  actNegligent : Evidence := .no
  actReckless : Evidence := .no
  attempted : Evidence := .no
  dangerLife : Evidence := .no
  dangerProperty : Evidence := .no
  severeHarm : Evidence := .no
  massHarm : Evidence := .no
  deathCaused : Evidence := .no
  deathReckless : Evidence := .no
  lessSevere : Evidence := .no
  -- §§ 307, 308, 313
  nuclearUndertaking : Evidence := .no
  nuclearExplosion : Evidence := .no
  otherExplosion : Evidence := .no
  flood : Evidence := .no
  theftPurpose : Evidence := .no
  -- § 309
  harmIntent : Evidence := .no
  exposes : Evidence := .no
  unforeseeable : Evidence := .no
  suitable : Evidence := .no
  thingIntent : Evidence := .no
  environmentIntent : Evidence := .no
  animalIntent : Evidence := .no
  exposesObject : Evidence := .no
  -- § 310
  materials : Evidence := .no
  handles : Evidence := .no
  prepNuclear : Evidence := .no
  prepSpecific : Evidence := .no
  prepExplosive : Evidence := .no
  prepPersons : Evidence := .no
  prepThings : Evidence := .no
  -- § 311
  breach : Evidence := .no
  releases : Evidence := .no
  fission : Evidence := .no
  suitableHuman : Evidence := .no
  suitableProperty : Evidence := .no
  suitableEnvironment : Evidence := .no
  inFacility : Evidence := .no
  suitableOutside : Evidence := .no
  grossBreach : Evidence := .no
  -- § 312
  nuclearFacility : Evidence := .no
  faultyMake : Evidence := .no
  nuclearLink : Evidence := .no
  -- § 314
  waterSource : Evidence := .no
  goodsForSale : Evidence := .no
  poisons : Evidence := .no
  admixes : Evidence := .no
  sellsPoisoned : Evidence := .no
  -- § 314a
  voluntary : Evidence := .no
  abandoned : Evidence := .no
  dangerAverted : Evidence := .no
  beforeDamage : Evidence := .no
  avertedByOthers : Evidence := .no
  seriousEffort : Evidence := .no
  deriving Repr

private def f (label : String) (e : Evidence) (src : String) : Guard := Guard.fact label e [src]

def Act.endangered (h : Act) (s : String) : Guard :=
  .any [f "Gefahr für Leib oder Leben eines anderen Menschen" h.dangerLife s,
        f "Gefahr für fremde Sachen von bedeutendem Wert" h.dangerProperty s]
def Act.harm (h : Act) (s : String) : Guard :=
  .any [f "Schwere Gesundheitsschädigung eines anderen Menschen" h.severeHarm s,
        f "Gesundheitsschädigung einer großen Zahl von Menschen" h.massHarm s]
/-- Tod als Folge; bei `reckless` genügt wenigstens Leichtfertigkeit, sonst (§§ 312, 318) wird der Tod verlangt. -/
def Act.death (h : Act) (s : String) (reckless : Bool := true) : Guard :=
  .all ([f "Tod eines anderen Menschen verursacht" h.deathCaused s] ++
        if reckless then [f "Wenigstens leichtfertig" h.deathReckless s] else [])
def Act.lessCase (h : Act) (s : String) : Guard := f "Minder schwerer Fall" h.lessSevere s

-- § 307
def Act.nuclearTry (h : Act) : Guard := .all [
  f "Vorsatz" h.intent s307a1,
  f "Unternehmen, durch Freisetzen von Kernenergie eine Explosion herbeizuführen" h.nuclearUndertaking s307a1,
  f "Vorsätzliche Gefährdung" h.dangerIntent s307a1, h.endangered s307a1]
def Act.nuclearNegDanger (h : Act) : Guard := .all [
  f "Vorsatz hinsichtlich der Handlung" h.intent s307a2,
  f "Explosion durch Freisetzen von Kernenergie herbeigeführt" h.nuclearExplosion s307a2,
  f "Gefahr fahrlässig verursacht" h.dangerNegligent s307a2, h.endangered s307a2]
def Act.nuclearNegligent (h : Act) : Guard := .all [
  f "Fahrlässig gehandelt" h.actNegligent s307a4,
  f "Explosion durch Freisetzen von Kernenergie herbeigeführt" h.nuclearExplosion s307a4,
  f "Gefahr fahrlässig verursacht" h.dangerNegligent s307a4, h.endangered s307a4]
def Act.nuclearDeathTry (h : Act) : Guard := .all [h.nuclearTry, h.death s307a3n1]
def Act.nuclearDeathNeg (h : Act) : Guard := .all [h.nuclearNegDanger, h.death s307a3n2]
def Act.nuclearDeath (h : Act) : Guard := .all [.any [h.nuclearTry, h.nuclearNegDanger], h.death s307a3]

-- § 308
def Act.explosionElems (h : Act) (s : String) : Guard := .all [
  f "Explosion anders als durch Freisetzen von Kernenergie, namentlich durch Sprengstoff" h.otherExplosion s,
  h.endangered s]
def Act.explosion (h : Act) : Guard := .all [
  f "Vorsatz" h.intent s308a1, f "Vorsätzliche Gefährdung" h.dangerIntent s308a1, h.explosionElems s308a1]
def Act.explosionHarm (h : Act) : Guard := .all [h.explosion, h.harm s308a2]
def Act.explosionTheft (h : Act) : Guard := .all [h.explosion,
  f "Zur Begehung eines Diebstahls, Bandendiebstahls oder schweren Bandendiebstahls herbeigeführt" h.theftPurpose s308a3]
def Act.explosionTheftHarm (h : Act) : Guard := .all [h.explosionHarm,
  f "Zur Begehung eines Diebstahls, Bandendiebstahls oder schweren Bandendiebstahls herbeigeführt" h.theftPurpose s308a3]
def Act.explosionDeath (h : Act) : Guard := .all [h.explosion, h.death s308a4]
def Act.explosionLessBasic (h : Act) : Guard := .all [h.explosion, h.lessCase s308a5]
def Act.explosionLessHarm (h : Act) : Guard := .all [.any [h.explosionHarm, h.explosionTheft], h.lessCase s308a5]
def Act.explosionNegDanger (h : Act) : Guard := .all [
  f "Vorsatz hinsichtlich der Handlung" h.intent s308a6, h.explosionElems s308a6,
  f "Gefahr fahrlässig verursacht" h.dangerNegligent s308a6]
def Act.explosionNegligent (h : Act) : Guard := .all [
  f "Fahrlässig gehandelt" h.actNegligent s308a7, h.explosionElems s308a7,
  f "Gefahr fahrlässig verursacht" h.dangerNegligent s308a7]

-- § 309
def Act.radiationCore (h : Act) (s : String) : Guard := .all [
  f "Vorsatz" h.intent s, f "Absicht, die Gesundheit eines anderen Menschen zu schädigen" h.harmIntent s,
  f "Unternimmt es, Menschen ionisierender Strahlung auszusetzen" h.exposes s,
  f "Strahlung, die geeignet ist, die Gesundheit zu schädigen" h.suitable s]
def Act.radiationPerson (h : Act) : Guard := h.radiationCore s309a1
def Act.radiationMass (h : Act) : Guard := .all [h.radiationCore s309a2,
  f "Unübersehbare Zahl von Menschen" h.unforeseeable s309a2]
def Act.radiationHarm (h : Act) : Guard := .all [h.radiationPerson, h.harm s309a3]
def Act.radiationDeath (h : Act) : Guard := .all [.any [h.radiationPerson, h.radiationMass], h.death s309a4]
def Act.radiationLessBasic (h : Act) : Guard := .all [h.radiationPerson, h.lessCase s309a5]
def Act.radiationLessHarm (h : Act) : Guard := .all [h.radiationHarm, h.lessCase s309a5]
def Act.objectCore (h : Act) (s : String) : Guard := .all [
  f "Vorsatz" h.intent s,
  f "Sache, Gewässer, Luft, Boden, Tiere oder Pflanzen ionisierender Strahlung ausgesetzt" h.exposesObject s,
  f "Strahlung, die geeignet ist, solche Beeinträchtigungen, Veränderungen oder Schäden hervorzurufen" h.suitable s]
def Act.thingAim (h : Act) (s : String) : Guard :=
  f "Absicht, die Brauchbarkeit einer fremden Sache von bedeutendem Wert zu beeinträchtigen" h.thingIntent s
def Act.environmentAim (h : Act) (s : String) : Guard :=
  f "Absicht, nachhaltig ein Gewässer, die Luft oder den Boden nachteilig zu verändern" h.environmentIntent s
def Act.animalAim (h : Act) (s : String) : Guard :=
  f "Absicht, fremde Tiere oder Pflanzen von bedeutendem Wert zu schädigen" h.animalIntent s
def Act.anyObjectIntent (h : Act) (s : String) : Guard :=
  .any [h.thingAim s, h.environmentAim s, h.animalAim s]
def Act.objectIntro (h : Act) : Guard := .all [f "Vorsatz" h.intent s309a6, h.anyObjectIntent s309a6]
def Act.objectThing (h : Act) : Guard := .all [h.objectCore s309a6n1, h.thingAim s309a6n1]
def Act.objectEnvironment (h : Act) : Guard := .all [h.objectCore s309a6n2, h.environmentAim s309a6n2]
def Act.objectAnimal (h : Act) : Guard := .all [h.objectCore s309a6n3, h.animalAim s309a6n3]
def Act.objectOffence (h : Act) : Guard := .all [h.objectCore s309a6t, h.anyObjectIntent s309a6t]
def Act.objectAttempt (h : Act) : Guard := .all [f "Vorsatz" h.intent s309a6s2, h.anyObjectIntent s309a6s2,
  f "Unmittelbares Ansetzen" h.attempted s309a6s2]

-- § 310
def Act.prepHandling (h : Act) (s : String) : Guard := .all [
  f "Vorsatz" h.intent s,
  f "Kernbrennstoffe, radioaktive Stoffe, Sprengstoffe oder besondere Vorrichtungen" h.materials s,
  f "Hergestellt, verschafft, befördert, verwahrt oder überlassen" h.handles s]
def Act.prepNr1 (h : Act) (s : String) : Guard := .all [h.prepHandling s,
  f "Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1 oder § 309 Abs. 2" h.prepNuclear s,
  f "Bestimmtes Unternehmen" h.prepSpecific s]
def Act.prepNr2 (h : Act) (s : String) : Guard := .all [h.prepHandling s,
  f "Vorbereitung einer Straftat nach § 308 Abs. 1 durch Sprengstoff" h.prepExplosive s]
def Act.prepNr3 (h : Act) (s : String) : Guard := .all [h.prepHandling s,
  f "Vorbereitung einer Straftat nach § 309 Abs. 1" h.prepPersons s]
def Act.prepNr4 (h : Act) (s : String) : Guard := .all [h.prepHandling s,
  f "Vorbereitung einer Straftat nach § 309 Abs. 6" h.prepThings s]
def Act.prepIntro (h : Act) : Guard := .all [f "Vorsatz" h.intent s310a1,
  .any [f "Vorbereitung eines Unternehmens nach § 307 Abs. 1 oder § 309 Abs. 2" h.prepNuclear s310a1,
        f "Vorbereitung einer Straftat nach § 308 Abs. 1 durch Sprengstoff" h.prepExplosive s310a1,
        f "Vorbereitung einer Straftat nach § 309 Abs. 1" h.prepPersons s310a1,
        f "Vorbereitung einer Straftat nach § 309 Abs. 6" h.prepThings s310a1]]
def Act.prepTail (h : Act) : Guard :=
  .any [h.prepNr1 s310t, h.prepNr2 s310t, h.prepNr3 s310t, h.prepNr4 s310t]
def Act.prepLess (h : Act) : Guard := .all [h.prepNr1 s310a2, h.lessCase s310a2]
def Act.prepAttempt (h : Act) : Guard := .all [f "Vorsatz" h.intent s310a3,
  f "Unmittelbares Ansetzen" h.attempted s310a3,
  .any [f "Vorbereitung einer Straftat nach § 309 Abs. 1" h.prepPersons s310a3,
        f "Vorbereitung einer Straftat nach § 309 Abs. 6" h.prepThings s310a3]]

-- § 311
def Act.admin (h : Act) (s : String) : Guard :=
  f "Verletzung verwaltungsrechtlicher Pflichten (§ 330d Abs. 1 Nr. 4, 5, Abs. 2)" h.breach s
def Act.radiationAct (h : Act) (s : String) : Guard :=
  .any [f "Ionisierende Strahlen freigesetzt" h.releases s, f "Kernspaltungsvorgänge bewirkt" h.fission s]
def Act.suitableDamage (h : Act) (s : String) : Guard :=
  .any [f "Geeignet, Leib oder Leben eines anderen Menschen zu schädigen" h.suitableHuman s,
        f "Geeignet, fremde Sachen von bedeutendem Wert zu schädigen" h.suitableProperty s,
        f "Geeignet, erhebliche Schäden an Tieren, Pflanzen, Gewässern, Luft oder Boden herbeizuführen" h.suitableEnvironment s]
def Act.releaseIntro (h : Act) : Guard := .all [f "Vorsatz" h.intent s311a1, h.admin s311a1]
def Act.releaseNr1 (h : Act) : Guard := .all [f "Vorsatz" h.intent s311n1, h.admin s311n1,
  f "Ionisierende Strahlen freigesetzt" h.releases s311n1]
def Act.releaseNr2 (h : Act) : Guard := .all [f "Vorsatz" h.intent s311n2, h.admin s311n2,
  f "Kernspaltungsvorgänge bewirkt" h.fission s311n2]
def Act.release (h : Act) : Guard := .all [f "Vorsatz" h.intent s311t, h.admin s311t,
  h.radiationAct s311t, h.suitableDamage s311t]
def Act.releaseAttempt (h : Act) : Guard := .all [f "Vorsatz" h.intent s311a2, h.admin s311a2,
  h.radiationAct s311a2, f "Unmittelbares Ansetzen" h.attempted s311a2]
def Act.negligentBase (h : Act) (s : String) : Guard := .all [f "Fahrlässig" h.actNegligent s,
  h.admin s, h.radiationAct s, h.suitableDamage s]
def Act.negligentFacility (h : Act) (s : String) : Guard := .all [h.negligentBase s,
  f "Beim Betrieb einer Anlage" h.inFacility s,
  f "Geeignet, eine Schädigung außerhalb des zur Anlage gehörenden Bereichs herbeizuführen" h.suitableOutside s]
def Act.negligentGross (h : Act) (s : String) : Guard := .all [h.negligentBase s,
  .neg (.all [f "Beim Betrieb einer Anlage" h.inFacility s,
              f "Geeignet, eine Schädigung außerhalb des zur Anlage gehörenden Bereichs herbeizuführen" h.suitableOutside s]),
  f "Grobe Verletzung verwaltungsrechtlicher Pflichten" h.grossBreach s]
def Act.negligentIntro (h : Act) : Guard := h.negligentBase s311a3
def Act.negligentRelease (h : Act) : Guard := .any [h.negligentFacility s311a3t, h.negligentGross s311a3t]

-- § 312
def Act.faulty (h : Act) (s : String) : Guard := .all [
  f "Kerntechnische Anlage oder dafür bestimmte Gegenstände" h.nuclearFacility s,
  f "Fehlerhaft hergestellt oder geliefert" h.faultyMake s,
  f "Gefahr hängt mit Kernspaltung oder radioaktiver Strahlung zusammen" h.nuclearLink s,
  h.endangered s]
def Act.faultyFacility (h : Act) : Guard := .all [
  f "Vorsatz" h.intent s312a1, f "Vorsätzliche Gefährdung" h.dangerIntent s312a1, h.faulty s312a1]
def Act.faultyAttempt (h : Act) : Guard := .all [f "Vorsatz" h.intent s312a2,
  f "Kerntechnische Anlage oder dafür bestimmte Gegenstände" h.nuclearFacility s312a2,
  f "Fehlerhaft hergestellt oder geliefert" h.faultyMake s312a2,
  f "Unmittelbares Ansetzen" h.attempted s312a2]
def Act.faultyHarm (h : Act) : Guard := .all [h.faultyFacility, h.harm s312a3]
def Act.faultyDeath (h : Act) : Guard := .all [h.faultyFacility, h.death s312a4 false]
def Act.faultyLessHarm (h : Act) : Guard := .all [h.faultyHarm, h.lessCase s312a5]
def Act.faultyLessDeath (h : Act) : Guard := .all [h.faultyDeath, h.lessCase s312a5]
def Act.faultyNeg (h : Act) : Guard := h.faulty s312a6
def Act.faultyNegDanger (h : Act) : Guard := .all [f "Vorsatz hinsichtlich der Handlung" h.intent s312a6n1,
  h.faulty s312a6n1, f "Gefahr fahrlässig verursacht" h.dangerNegligent s312a6n1]
def Act.faultyReckless (h : Act) : Guard := .all [f "Leichtfertig gehandelt" h.actReckless s312a6n2,
  h.faulty s312a6n2, f "Gefahr fahrlässig verursacht" h.dangerNegligent s312a6n2]
def Act.faultyNegTail (h : Act) : Guard := .any [
  .all [f "Vorsatz hinsichtlich der Handlung" h.intent s312a6t, h.faulty s312a6t,
        f "Gefahr fahrlässig verursacht" h.dangerNegligent s312a6t],
  .all [f "Leichtfertig gehandelt" h.actReckless s312a6t, h.faulty s312a6t,
        f "Gefahr fahrlässig verursacht" h.dangerNegligent s312a6t]]

-- § 313
def Act.floodElems (h : Act) (s : String) : Guard := .all [f "Überschwemmung herbeigeführt" h.flood s, h.endangered s]
def Act.flooding (h : Act) : Guard := .all [
  f "Vorsatz" h.intent s313a1, f "Vorsätzliche Gefährdung" h.dangerIntent s313a1, h.floodElems s313a1]
def Act.floodHarm (h : Act) : Guard := .all [h.flooding, h.harm s313a2]
def Act.floodDeath (h : Act) : Guard := .all [h.flooding, h.death s313a2]
def Act.floodLessBasic (h : Act) : Guard := .all [h.flooding, h.lessCase s313a2]
def Act.floodLessHarm (h : Act) : Guard := .all [h.floodHarm, h.lessCase s313a2]
def Act.floodNegDanger (h : Act) : Guard := .all [f "Vorsatz hinsichtlich der Handlung" h.intent s313a2,
  h.floodElems s313a2, f "Gefahr fahrlässig verursacht" h.dangerNegligent s313a2]
def Act.floodNegligent (h : Act) : Guard := .all [f "Fahrlässig gehandelt" h.actNegligent s313a2,
  h.floodElems s313a2, f "Gefahr fahrlässig verursacht" h.dangerNegligent s313a2]

-- § 314
def Act.poisonAct (h : Act) (s : String) : Guard :=
  .any [f "Vergiftet" h.poisons s, f "Gesundheitsschädliche Stoffe beigemischt" h.admixes s]
def Act.poisonIntro (h : Act) : Guard := .all [f "Vorsatz" h.intent s314a1,
  .any [h.poisonAct s314a1, f "Vergiftete Gegenstände verkauft, feilgehalten oder in den Verkehr gebracht" h.sellsPoisoned s314a1]]
def Act.poisonWater (h : Act) : Guard := .all [f "Vorsatz" h.intent s314n1,
  f "Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern" h.waterSource s314n1]
def Act.poisonGoods (h : Act) : Guard := .all [f "Vorsatz" h.intent s314n2,
  f "Gegenstände, die zum öffentlichen Verkauf oder Verbrauch bestimmt sind" h.goodsForSale s314n2]
def Act.poisoning (h : Act) : Guard := .all [f "Vorsatz" h.intent s314t,
  .any [.all [f "Wasserversorgung" h.waterSource s314t, h.poisonAct s314t],
        .all [f "Gegenstände zum öffentlichen Verkauf oder Verbrauch" h.goodsForSale s314t, h.poisonAct s314t],
        .all [f "Gegenstände zum öffentlichen Verkauf oder Verbrauch" h.goodsForSale s314t,
              f "Vergiftete Gegenstände verkauft, feilgehalten oder in den Verkehr gebracht" h.sellsPoisoned s314t]]]
def Act.poisonHarm (h : Act) : Guard := .all [h.poisoning, h.harm s314a2]
def Act.poisonDeath (h : Act) : Guard := .all [h.poisoning, h.death s314a2]
def Act.poisonLess (h : Act) : Guard := .all [h.poisoning, h.lessCase s314a2]

-- § 314a
def Act.averted (h : Act) (s : String) : Guard :=
  .any [f "Gefahr abgewendet" h.dangerAverted s,
        .all [Guard.fact "Gefahr ohne Zutun des Täters abgewendet" h.avertedByOthers [s, r4],
              Guard.fact "Freiwilliges und ernsthaftes Bemühen" h.seriousEffort [s, r4]]]
def Act.abandonOrAvert (h : Act) (s : String) : Guard := .all [f "Freiwillig" h.voluntary s,
  .any [f "Weitere Ausführung der Tat aufgegeben" h.abandoned s, h.averted s]]
def Act.avertBefore (h : Act) (s : String) : Guard := .all [f "Freiwillig" h.voluntary s,
  h.averted s, f "Bevor ein erheblicher Schaden entsteht" h.beforeDamage s]
def Act.reueNuclear (h : Act) : Guard := .all [.any [h.nuclearTry, h.radiationMass], h.abandonOrAvert r1]
def Act.reueAbandon (h : Act) : Guard := .all [.any [h.radiationPerson, h.poisoning], h.abandonOrAvert r2n1]
def Act.reueAvert (h : Act) : Guard := .all [
  .any [h.nuclearNegDanger, h.explosion, h.explosionNegDanger, h.objectOffence, h.release,
        h.faultyFacility, h.faultyNegDanger, h.flooding, h.floodNegDanger], h.avertBefore r2n2]
def Act.noPunishNegligent (h : Act) : Guard := .all [
  .any [h.nuclearNegligent, h.explosionNegligent, h.negligentRelease, h.faultyReckless, h.floodNegligent],
  h.avertBefore r3n1]
def Act.noPunishPreparation (h : Act) : Guard := .all [h.prepTail, h.abandonOrAvert r3n2]
def Act.effort (h : Act) : Guard := .all [f "Freiwillig" h.voluntary r4,
  f "Gefahr ohne Zutun des Täters abgewendet" h.avertedByOthers r4, f "Freiwilliges und ernsthaftes Bemühen" h.seriousEffort r4]

def Act.findings (h : Act) : List (Branch String) :=
  let b := fun (id src : String) (out : String) (g : Guard) => (⟨id, [src], h.actor, out, g, none⟩ : Branch String)
  let t := fun (name : String) (r : Range) => s!"{name}: {r.text}"
  let kann := fun (r : Range) => s!"Milderung nach § 49 Abs. 2 möglich: {(discretionary r).text}"
  [b "stgb-307-1" s307a1 (t "Unternehmen einer Kernenergie-Explosion mit Gefährdung" (atLeast 5)) h.nuclearTry,
   b "stgb-307-2" s307a2 (t "Kernenergie-Explosion mit fahrlässiger Gefährdung" (span 12 120)) h.nuclearNegDanger,
   b "stgb-307-3" s307a3 "Tod wenigstens leichtfertig verursacht: Strafe verschärft nach Nr. 1 oder 2" h.nuclearDeath,
   b "stgb-307-3-1" s307a3n1 "Tod nach Absatz 1: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren" h.nuclearDeathTry,
   b "stgb-307-3-2" s307a3n2 (t "Tod nach Absatz 2" (atLeast 5)) h.nuclearDeathNeg,
   b "stgb-307-4" s307a4 (t "Fahrlässige Kernenergie-Explosion mit fahrlässiger Gefahr" (upTo 36)) h.nuclearNegligent,
   b "stgb-308-1" s308a1 (t "Sprengstoffexplosion mit Gefährdung" (atLeast 1)) h.explosion,
   b "stgb-308-2" s308a2 (t "Schwere oder massenhafte Gesundheitsschädigung" (atLeast 2)) h.explosionHarm,
   b "stgb-308-3-1" s308a3 (t "Explosion zur Begehung eines Diebstahls in den Fällen des Absatzes 1" (atLeast 2)) h.explosionTheft,
   b "stgb-308-3-2" s308a3 (t "Explosion zur Begehung eines Diebstahls in den Fällen des Absatzes 2" (atLeast 5)) h.explosionTheftHarm,
   b "stgb-308-4" s308a4 "Tod wenigstens leichtfertig verursacht: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren" h.explosionDeath,
   b "stgb-308-5-1" s308a5 (t "Minder schwerer Fall des Absatzes 1" (span 6 60)) h.explosionLessBasic,
   b "stgb-308-5-2" s308a5 (t "Minder schwerer Fall der Absätze 2 und 3" (span 12 120)) h.explosionLessHarm,
   b "stgb-308-6" s308a6 (t "Explosion, Gefahr fahrlässig verursacht" (upTo 60)) h.explosionNegDanger,
   b "stgb-308-7" s308a7 (t "Fahrlässige Explosion, Gefahr fahrlässig verursacht" (upTo 36)) h.explosionNegligent,
   b "stgb-309-1" s309a1 (t "Missbrauch ionisierender Strahlen gegen einen Menschen" (span 12 120)) h.radiationPerson,
   b "stgb-309-2" s309a2 (t "Strahlung gegen eine unübersehbare Zahl von Menschen" (atLeast 5)) h.radiationMass,
   b "stgb-309-3" s309a3 (t "Schwere oder massenhafte Gesundheitsschädigung" (atLeast 2)) h.radiationHarm,
   b "stgb-309-4" s309a4 "Tod wenigstens leichtfertig verursacht: lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren" h.radiationDeath,
   b "stgb-309-5-1" s309a5 (t "Minder schwerer Fall des Absatzes 1" (span 6 60)) h.radiationLessBasic,
   b "stgb-309-5-2" s309a5 (t "Minder schwerer Fall des Absatzes 3" (span 12 120)) h.radiationLessHarm,
   b "stgb-309-6" s309a6 "Strahlung gegen Sachen, Umwelt oder Tiere in der Absicht nach Nummern 1 bis 3" h.objectIntro,
   b "stgb-309-6-1" s309a6n1 "Absicht, die Brauchbarkeit einer fremden Sache von bedeutendem Wert zu beeinträchtigen" h.objectThing,
   b "stgb-309-6-2" s309a6n2 "Absicht, Gewässer, Luft oder Boden nachhaltig nachteilig zu verändern" h.objectEnvironment,
   b "stgb-309-6-3" s309a6n3 "Absicht, fremde Tiere oder Pflanzen von bedeutendem Wert zu schädigen" h.objectAnimal,
   b "stgb-309-6-tail" s309a6t (t "Aussetzen von Sachen, Umwelt oder Tieren ionisierender Strahlung" (upTo 60)) h.objectOffence,
   b "stgb-309-6-attempt" s309a6s2 "Der Versuch ist strafbar" h.objectAttempt,
   b "stgb-310-1" s310a1 "Vorbereitung eines Explosions- oder Strahlungsverbrechens" h.prepIntro,
   b "stgb-310-1-1" s310n1 (t "Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1 oder § 309 Abs. 2" (span 12 120)) (h.prepNr1 s310n1),
   b "stgb-310-1-2" s310n2 (t "Vorbereitung einer Sprengstofftat nach § 308 Abs. 1" (span 6 60)) (h.prepNr2 s310n2),
   b "stgb-310-1-3" s310n3 (t "Vorbereitung einer Tat nach § 309 Abs. 1" (span 6 60)) (h.prepNr3 s310n3),
   b "stgb-310-1-4" s310n4 (t "Vorbereitung einer Tat nach § 309 Abs. 6" (upTo 36)) (h.prepNr4 s310n4),
   b "stgb-310-1-tail" s310t "Herstellen, Verschaffen, Befördern, Verwahren oder Überlassen der Stoffe ist strafbar" h.prepTail,
   b "stgb-310-2" s310a2 (t "Minder schwerer Fall der Nummer 1" (span 6 60)) h.prepLess,
   b "stgb-310-3" s310a3 "Der Versuch ist in den Fällen der Nummern 3 und 4 strafbar" h.prepAttempt,
   b "stgb-311-1" s311a1 "Handeln unter Verletzung verwaltungsrechtlicher Pflichten" h.releaseIntro,
   b "stgb-311-1-1" s311n1 "Ionisierende Strahlen freigesetzt" h.releaseNr1,
   b "stgb-311-1-2" s311n2 "Kernspaltungsvorgänge bewirkt" h.releaseNr2,
   b "stgb-311-1-tail" s311t (t "Freisetzen ionisierender Strahlen" (upTo 60)) h.release,
   b "stgb-311-2" s311a2 "Der Versuch ist strafbar" h.releaseAttempt,
   b "stgb-311-3" s311a3 "Fahrlässige Handlung im Sinne des Absatzes 1" h.negligentIntro,
   b "stgb-311-3-1" s311a3n1 "Fahrlässig beim Betrieb einer Anlage mit Eignung zur Schädigung außerhalb" (h.negligentFacility s311a3n1),
   b "stgb-311-3-2" s311a3n2 "Fahrlässig in sonstigen Fällen unter grober Verletzung verwaltungsrechtlicher Pflichten" (h.negligentGross s311a3n2),
   b "stgb-311-3-tail" s311a3t (t "Fahrlässiges Freisetzen ionisierender Strahlen" (upTo 24)) h.negligentRelease,
   b "stgb-312-1" s312a1 (t "Fehlerhafte Herstellung einer kerntechnischen Anlage" (span 3 60)) h.faultyFacility,
   b "stgb-312-2" s312a2 "Der Versuch ist strafbar" h.faultyAttempt,
   b "stgb-312-3" s312a3 (t "Schwere oder massenhafte Gesundheitsschädigung" (span 12 120)) h.faultyHarm,
   b "stgb-312-4" s312a4 (t "Tod eines Menschen verursacht" (atLeast 3)) h.faultyDeath,
   b "stgb-312-5-1" s312a5 (t "Minder schwerer Fall des Absatzes 3" (span 6 60)) h.faultyLessHarm,
   b "stgb-312-5-2" s312a5 (t "Minder schwerer Fall des Absatzes 4" (span 12 120)) h.faultyLessDeath,
   b "stgb-312-6" s312a6 "Fahrlässige oder leichtfertige Begehung in den Fällen des Absatzes 1" h.faultyNeg,
   b "stgb-312-6-1" s312a6n1 "Gefahr fahrlässig verursacht" h.faultyNegDanger,
   b "stgb-312-6-2" s312a6n2 "Leichtfertig gehandelt, Gefahr fahrlässig verursacht" h.faultyReckless,
   b "stgb-312-6-tail" s312a6t (t "Fahrlässige Gefahrverursachung" (upTo 36)) h.faultyNegTail,
   b "stgb-313-1" s313a1 (t "Herbeiführen einer Überschwemmung mit Gefährdung" (span 12 120)) h.flooding,
   b "stgb-313-2-harm" s313a2 (t "Überschwemmung mit schwerer oder massenhafter Gesundheitsschädigung (§ 308 Abs. 2)" (atLeast 2)) h.floodHarm,
   b "stgb-313-2-death" s313a2 "Überschwemmung mit Tod (§ 308 Abs. 4): lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren" h.floodDeath,
   b "stgb-313-2-less-1" s313a2 (t "Minder schwerer Fall (§ 308 Abs. 5), Grundfall" (span 6 60)) h.floodLessBasic,
   b "stgb-313-2-less-2" s313a2 (t "Minder schwerer Fall (§ 308 Abs. 5), Gesundheitsschädigung" (span 12 120)) h.floodLessHarm,
   b "stgb-313-2-neg-danger" s313a2 (t "Überschwemmung, Gefahr fahrlässig verursacht (§ 308 Abs. 6)" (upTo 60)) h.floodNegDanger,
   b "stgb-313-2-negligent" s313a2 (t "Fahrlässige Überschwemmung, Gefahr fahrlässig verursacht (§ 308 Abs. 7)" (upTo 36)) h.floodNegligent,
   b "stgb-314-1" s314a1 "Vergiften, Beimischen oder Inverkehrbringen vergifteter Gegenstände" h.poisonIntro,
   b "stgb-314-1-1" s314n1 "Wasser in gefassten Quellen, Brunnen, Leitungen oder Trinkwasserspeichern" h.poisonWater,
   b "stgb-314-1-2" s314n2 "Gegenstände, die zum öffentlichen Verkauf oder Verbrauch bestimmt sind" h.poisonGoods,
   b "stgb-314-1-tail" s314t (t "Gemeingefährliche Vergiftung" (span 12 120)) h.poisoning,
   b "stgb-314-2-harm" s314a2 (t "Vergiftung mit schwerer oder massenhafter Gesundheitsschädigung (§ 308 Abs. 2)" (atLeast 2)) h.poisonHarm,
   b "stgb-314-2-death" s314a2 "Vergiftung mit Tod (§ 308 Abs. 4): lebenslange Freiheitsstrafe oder Freiheitsstrafe nicht unter zehn Jahren" h.poisonDeath,
   b "stgb-314-2-less" s314a2 (t "Minder schwerer Fall (§ 308 Abs. 5)" (span 6 60)) h.poisonLess,
   b "stgb-314a-1" r1 (kann (atLeast 5)) h.reueNuclear,
   b "stgb-314a-2-1" r2n1 (kann (span 12 120) ++ "; Absehen von Strafe möglich") h.reueAbandon,
   b "stgb-314a-2-2" r2n2 (kann (span 12 120) ++ "; Absehen von Strafe möglich") h.reueAvert,
   b "stgb-314a-3-1" r3n1 "Keine Strafe: Gefahr freiwillig abgewendet, bevor ein erheblicher Schaden entsteht" h.noPunishNegligent,
   b "stgb-314a-3-2" r3n2 "Keine Strafe wegen Vorbereitung: Ausführung freiwillig aufgegeben oder Gefahr abgewendet" h.noPunishPreparation,
   b "stgb-314a-4" r4 "Wird die Gefahr ohne Zutun des Täters abgewendet, genügt sein freiwilliges und ernsthaftes Bemühen" h.effort]

namespace Examples

def nuc : Act := { actor := "Anton Weiss", nuclearUndertaking := .yes, dangerLife := .yes }
def nucNeg : Act := { actor := "Bruno Keil", nuclearExplosion := .yes, dangerLife := .yes, dangerIntent := .no, dangerNegligent := .yes }
def boom : Act := { actor := "Clara Dorn", otherExplosion := .yes, dangerProperty := .yes }
def rad : Act := { actor := "Dora Stein", harmIntent := .yes, exposes := .yes, suitable := .yes }
def radObj : Act := { actor := "Emil Roth", exposesObject := .yes, suitable := .yes, thingIntent := .yes }
def prep : Act := { actor := "Fritz Lenz", materials := .yes, handles := .yes, prepNuclear := .yes, prepSpecific := .yes }
def leak : Act := { actor := "Gerda Voss", breach := .yes, releases := .yes, suitableHuman := .yes }
def plant : Act := { actor := "Hans Koch", nuclearFacility := .yes, faultyMake := .yes, nuclearLink := .yes, dangerLife := .yes }
def flood : Act := { actor := "Ida Brandt", flood := .yes, dangerLife := .yes }
def poison : Act := { actor := "Jan Fuchs", waterSource := .yes, poisons := .yes }
def death : Act → Act := fun h => { h with deathCaused := .yes, deathReckless := .yes }

theorem nuclear_needs_undertaking_danger_and_recklessness :
    nuc.nuclearTry.established ∧ nucNeg.nuclearNegDanger.established ∧
    (death nuc).nuclearDeath.established ∧ (death nuc).nuclearDeathTry.established ∧
    (death nucNeg).nuclearDeathNeg.established ∧
    ({ nuc with dangerLife := .no } : Act).nuclearTry.established false ∧
    ({ nuc with nuclearUndertaking := .no } : Act).nuclearTry.established false ∧
    ({ nuc with dangerIntent := .no } : Act).nuclearTry.established false ∧
    ({ nucNeg with dangerNegligent := .no } : Act).nuclearNegDanger.established false ∧
    ({ nuc with deathCaused := .yes } : Act).nuclearDeathTry.established false ∧
    (atLeast 5).minMonths = 60 := by decide +kernel

theorem explosion_needs_danger_and_other_means :
    boom.explosion.established ∧ ({ boom with severeHarm := .yes } : Act).explosionHarm.established ∧
    ({ boom with theftPurpose := .yes } : Act).explosionTheft.established ∧
    ({ boom with massHarm := .yes, theftPurpose := .yes } : Act).explosionTheftHarm.established ∧
    (death boom).explosionDeath.established ∧
    ({ boom with lessSevere := .yes } : Act).explosionLessBasic.established ∧
    ({ boom with dangerProperty := .no } : Act).explosion.established false ∧
    ({ boom with otherExplosion := .no } : Act).explosion.established false ∧
    ({ boom with deathCaused := .yes } : Act).explosionDeath.established false ∧
    ({ boom with dangerIntent := .no, dangerNegligent := .yes } : Act).explosionNegDanger.established ∧
    ({ boom with dangerIntent := .no, intent := .no, actNegligent := .yes, dangerNegligent := .yes } : Act).explosionNegligent.established ∧
    ({ boom with intent := .no, dangerNegligent := .yes } : Act).explosionNegDanger.established false ∧
    ({ boom with theftPurpose := .no } : Act).explosionTheft.established false := by decide +kernel

theorem radiation_needs_intent_exposure_and_suitability :
    rad.radiationPerson.established ∧ ({ rad with unforeseeable := .yes } : Act).radiationMass.established ∧
    ({ rad with severeHarm := .yes } : Act).radiationHarm.established ∧
    radObj.objectOffence.established ∧ radObj.objectThing.established ∧
    ({ radObj with attempted := .yes, exposesObject := .no } : Act).objectAttempt.established ∧
    ({ rad with harmIntent := .no } : Act).radiationPerson.established false ∧
    ({ rad with exposes := .no } : Act).radiationPerson.established false ∧
    ({ rad with suitable := .no } : Act).radiationPerson.established false ∧
    ({ radObj with thingIntent := .no } : Act).objectOffence.established false ∧
    ({ radObj with suitable := .no } : Act).objectThing.established false ∧
    radObj.objectAttempt.established false := by decide +kernel

theorem preparation_needs_materials_handling_and_target :
    (prep.prepNr1 s310n1).established ∧ prep.prepTail.established ∧
    (({ prep with prepNuclear := .no, prepExplosive := .yes } : Act).prepNr2 s310n2).established ∧
    ({ prep with prepNuclear := .no, prepPersons := .yes, handles := .no, attempted := .yes } : Act).prepAttempt.established ∧
    ({ prep with lessSevere := .yes } : Act).prepLess.established ∧
    (({ prep with prepSpecific := .no } : Act).prepNr1 s310n1).established false ∧
    ({ prep with materials := .no } : Act).prepTail.established false ∧
    ({ prep with handles := .no } : Act).prepTail.established false ∧
    ({ prep with prepNuclear := .no, prepPersons := .yes, handles := .no } : Act).prepAttempt.established false := by decide +kernel

theorem release_and_faulty_plant_need_breach_and_link :
    leak.release.established ∧ ({ leak with releases := .no, fission := .yes } : Act).releaseNr2.established ∧
    ({ leak with intent := .no, actNegligent := .yes, inFacility := .yes, suitableOutside := .yes } : Act).negligentRelease.established ∧
    (({ leak with intent := .no, actNegligent := .yes, grossBreach := .yes } : Act).negligentGross s311a3n2).established ∧
    ({ leak with breach := .no } : Act).release.established false ∧
    ({ leak with suitableHuman := .no } : Act).release.established false ∧
    ({ leak with intent := .no, actNegligent := .yes } : Act).negligentRelease.established false ∧
    plant.faultyFacility.established ∧ ({ plant with severeHarm := .yes } : Act).faultyHarm.established ∧
    (death plant).faultyDeath.established ∧
    ({ plant with nuclearLink := .no } : Act).faultyFacility.established false ∧
    ({ plant with faultyMake := .no } : Act).faultyFacility.established false ∧
    ({ plant with dangerLife := .no } : Act).faultyFacility.established false ∧
    ({ plant with actReckless := .yes, intent := .no, dangerIntent := .no, dangerNegligent := .yes } : Act).faultyReckless.established ∧
    ({ plant with actReckless := .no, intent := .no, dangerNegligent := .yes } : Act).faultyReckless.established false := by decide +kernel

theorem flood_and_poisoning_follow_the_explosion_consequences :
    flood.flooding.established ∧ ({ flood with severeHarm := .yes } : Act).floodHarm.established ∧
    (death flood).floodDeath.established ∧
    ({ flood with dangerLife := .no } : Act).flooding.established false ∧
    poison.poisoning.established ∧ ({ poison with poisons := .no, admixes := .yes } : Act).poisoning.established ∧
    ({ poison with waterSource := .no, goodsForSale := .yes, poisons := .no, sellsPoisoned := .yes } : Act).poisoning.established ∧
    (death poison).poisonDeath.established ∧
    ({ poison with poisons := .no } : Act).poisoning.established false ∧
    ({ poison with waterSource := .no } : Act).poisoning.established false ∧
    ({ poison with intent := .no } : Act).poisoning.established false ∧
    ({ poison with deathCaused := .yes } : Act).poisonDeath.established false := by decide +kernel

theorem repentance_needs_voluntariness_and_averting :
    ({ nuc with voluntary := .yes, abandoned := .yes } : Act).reueNuclear.established ∧
    ({ rad with voluntary := .yes, dangerAverted := .yes } : Act).reueAbandon.established ∧
    ({ boom with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes } : Act).reueAvert.established ∧
    ({ boom with voluntary := .yes, avertedByOthers := .yes, seriousEffort := .yes, beforeDamage := .yes } : Act).reueAvert.established ∧
    ({ prep with voluntary := .yes, abandoned := .yes } : Act).noPunishPreparation.established ∧
    ({ nuc with abandoned := .yes } : Act).reueNuclear.established false ∧
    ({ nuc with voluntary := .yes } : Act).reueNuclear.established false ∧
    ({ boom with voluntary := .yes, dangerAverted := .yes } : Act).reueAvert.established false ∧
    ({ boom with voluntary := .yes, avertedByOthers := .yes, beforeDamage := .yes } : Act).reueAvert.established false ∧
    ({ prep with abandoned := .yes } : Act).noPunishPreparation.established false := by decide +kernel

private def demo (id description : String) (h : Act) : PackageCase :=
  ⟨"stgb-" ++ id, description, h.findings, none, [],
    ["Vorsatz und Fahrlässigkeit, Explosion, Überschwemmung, Strahlung, Gefährdung, Folgen, Pflichtverletzung, Eignung, Freiwilligkeit und Gefahrabwendung sind festgestellt."]⟩

def cases : List PackageCase := [
  demo "307-undertaking" "Der Täter unternimmt es, durch Freisetzen von Kernenergie eine Explosion herbeizuführen, und gefährdet dadurch Menschen." nuc,
  demo "307-no-danger" "Der Versuch der Kernexplosion gefährdet weder Menschen noch fremde Sachen von bedeutendem Wert." { nuc with dangerLife := .no },
  demo "307-negligent-danger" "Die Kernexplosion wird vorsätzlich herbeigeführt, die Gefahr für Menschen aber nur fahrlässig verursacht." nucNeg,
  demo "307-death-undertaking" "Beim Unternehmen der Kernexplosion stirbt leichtfertig verursacht ein Mensch." (death nuc),
  demo "307-death-negligent-danger" "Bei der Kernexplosion mit fahrlässiger Gefahr stirbt leichtfertig verursacht ein Mensch." (death nucNeg),
  demo "307-death-not-reckless" "Ein Mensch stirbt, der Täter handelte aber nicht einmal leichtfertig." { nuc with deathCaused := .yes },
  demo "307-fully-negligent" "Der Täter führt die Kernexplosion fahrlässig herbei und verursacht die Gefahr fahrlässig." { nucNeg with intent := .no, actNegligent := .yes },
  demo "308-explosion" "Der Täter sprengt ein Gebäude und gefährdet dadurch fremde Sachen von bedeutendem Wert." boom,
  demo "308-harm" "Die Sprengung verursacht eine schwere Gesundheitsschädigung." { boom with severeHarm := .yes },
  demo "308-theft" "Ein Geldautomat wird gesprengt, um den Inhalt zu stehlen." { boom with theftPurpose := .yes },
  demo "308-theft-harm" "Der Geldautomat wird gesprengt; viele Passanten werden gesundheitlich geschädigt." { boom with massHarm := .yes, theftPurpose := .yes },
  demo "308-death" "Bei der Sprengung stirbt ein Mensch, der Täter handelte leichtfertig." (death boom),
  demo "308-less-basic" "Die Sprengung ist ein minder schwerer Fall." { boom with lessSevere := .yes },
  demo "308-less-harm" "Die Sprengung verursacht eine schwere Gesundheitsschädigung und ist ein minder schwerer Fall." { boom with severeHarm := .yes, lessSevere := .yes },
  demo "308-negligent-danger" "Der Täter sprengt vorsätzlich, verursacht die Gefahr aber fahrlässig." { boom with dangerIntent := .no, dangerNegligent := .yes },
  demo "308-fully-negligent" "Eine Explosion wird fahrlässig herbeigeführt und die Gefahr fahrlässig verursacht." { boom with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes },
  demo "308-no-danger" "Die Sprengung gefährdet weder Menschen noch fremde Sachen von bedeutendem Wert." { boom with dangerProperty := .no },
  demo "308-no-explosion" "Es kommt zu keiner Explosion." { boom with otherExplosion := .no },
  demo "309-person" "Der Täter setzt in Schädigungsabsicht einen Menschen gesundheitsschädlicher Strahlung aus." rad,
  demo "309-mass" "Der Täter will eine unübersehbare Zahl von Menschen der Strahlung aussetzen." { rad with unforeseeable := .yes },
  demo "309-harm" "Die Bestrahlung verursacht eine schwere Gesundheitsschädigung." { rad with severeHarm := .yes },
  demo "309-death" "Die Bestrahlung führt leichtfertig verursacht zum Tod." (death rad),
  demo "309-less-basic" "Die Bestrahlung ist ein minder schwerer Fall." { rad with lessSevere := .yes },
  demo "309-less-harm" "Die Bestrahlung verursacht eine schwere Gesundheitsschädigung, ist aber minder schwer." { rad with severeHarm := .yes, lessSevere := .yes },
  demo "309-no-harm-intent" "Dem Täter fehlt die Absicht, die Gesundheit zu schädigen." { rad with harmIntent := .no },
  demo "309-not-suitable" "Die Strahlung ist nicht geeignet, die Gesundheit zu schädigen." { rad with suitable := .no },
  demo "309-thing" "Der Täter bestrahlt in der Absicht, eine fremde Sache von bedeutendem Wert unbrauchbar zu machen, diese Sache." radObj,
  demo "309-environment" "Der Täter bestrahlt in der Absicht, den Boden nachhaltig zu verändern, ein Grundstück." { radObj with thingIntent := .no, environmentIntent := .yes },
  demo "309-animal" "Der Täter bestrahlt in der Absicht, fremde Tiere zu schädigen, einen Viehbestand." { radObj with thingIntent := .no, animalIntent := .yes },
  demo "309-object-attempt" "Der Täter setzt zur Bestrahlung einer Sache an, die Strahlung wirkt aber noch nicht ein." { radObj with attempted := .yes, exposesObject := .no },
  demo "309-object-no-intent" "Dem Täter fehlt jede Absicht nach Nummern 1 bis 3." { radObj with thingIntent := .no },
  demo "310-nuclear" "Der Täter beschafft Kernbrennstoff zur Vorbereitung eines bestimmten Unternehmens nach § 307 Abs. 1." prep,
  demo "310-explosive" "Der Täter beschafft Sprengstoff für eine bestimmte Sprengstofftat." { prep with prepNuclear := .no, prepExplosive := .yes },
  demo "310-persons" "Der Täter verwahrt radioaktives Material, um einen Menschen zu bestrahlen." { prep with prepNuclear := .no, prepPersons := .yes },
  demo "310-things" "Der Täter verwahrt radioaktives Material, um fremde Sachen zu bestrahlen." { prep with prepNuclear := .no, prepThings := .yes },
  demo "310-less" "Die Vorbereitung ist ein minder schwerer Fall." { prep with lessSevere := .yes },
  demo "310-attempt" "Der Täter setzt zur Beschaffung radioaktiven Materials an, besitzt es aber noch nicht." { prep with prepNuclear := .no, prepPersons := .yes, handles := .no, attempted := .yes },
  demo "310-not-specific" "Das Unternehmen ist noch nicht bestimmt." { prep with prepSpecific := .no },
  demo "310-no-materials" "Es sind keine Kernbrennstoffe, Sprengstoffe oder Vorrichtungen betroffen." { prep with materials := .no },
  demo "311-release" "Der Betreiber setzt unter Verletzung seiner Genehmigung ionisierende Strahlen frei, die Menschen schädigen können." leak,
  demo "311-fission" "Der Täter bewirkt unter Verletzung seiner Pflichten Kernspaltungsvorgänge." { leak with releases := .no, fission := .yes },
  demo "311-attempt" "Der Betreiber setzt zum Freisetzen an." { leak with attempted := .yes },
  demo "311-negligent-facility" "Beim Betrieb einer Anlage wird fahrlässig Strahlung freigesetzt, die außerhalb der Anlage schaden kann." { leak with intent := .no, actNegligent := .yes, inFacility := .yes, suitableOutside := .yes },
  demo "311-negligent-gross" "Außerhalb einer Anlage wird fahrlässig unter grober Pflichtverletzung Strahlung freigesetzt." { leak with intent := .no, actNegligent := .yes, grossBreach := .yes },
  demo "311-negligent-plain" "Es wird fahrlässig Strahlung freigesetzt, weder grob pflichtwidrig noch mit Wirkung außerhalb der Anlage." { leak with intent := .no, actNegligent := .yes },
  demo "311-no-breach" "Der Umgang mit der Strahlung verletzt keine verwaltungsrechtlichen Pflichten." { leak with breach := .no },
  demo "312-faulty" "Der Hersteller liefert fehlerhafte Bauteile für ein Kernkraftwerk und gefährdet dadurch Menschen." plant,
  demo "312-attempt" "Die fehlerhafte Lieferung wird begonnen, eine Gefahr entsteht noch nicht." { plant with dangerLife := .no, attempted := .yes },
  demo "312-harm" "Die fehlerhafte Anlage verursacht eine schwere Gesundheitsschädigung." { plant with severeHarm := .yes },
  demo "312-death" "Die fehlerhafte Anlage verursacht den Tod eines Menschen." (death plant),
  demo "312-less-harm" "Die Gesundheitsschädigung vieler Menschen ist ein minder schwerer Fall." { plant with massHarm := .yes, lessSevere := .yes },
  demo "312-less-death" "Der Todesfall ist ein minder schwerer Fall." { death plant with lessSevere := .yes },
  demo "312-negligent-danger" "Der Hersteller liefert vorsätzlich fehlerhaft, verursacht die Gefahr aber fahrlässig." { plant with dangerIntent := .no, dangerNegligent := .yes },
  demo "312-reckless" "Der Hersteller liefert leichtfertig fehlerhaft und verursacht die Gefahr fahrlässig." { plant with intent := .no, dangerIntent := .no, actReckless := .yes, dangerNegligent := .yes },
  demo "312-no-link" "Die Gefahr hängt nicht mit Kernspaltung oder Strahlung zusammen." { plant with nuclearLink := .no },
  demo "313-flood" "Der Täter öffnet einen Deich und gefährdet dadurch Menschen." flood,
  demo "313-harm" "Die Überschwemmung verursacht eine schwere Gesundheitsschädigung." { flood with severeHarm := .yes },
  demo "313-death" "Die Überschwemmung führt leichtfertig verursacht zum Tod." (death flood),
  demo "313-less" "Die Überschwemmung ist ein minder schwerer Fall." { flood with lessSevere := .yes },
  demo "313-less-harm" "Die Überschwemmung verursacht eine schwere Gesundheitsschädigung, ist aber minder schwer." { flood with severeHarm := .yes, lessSevere := .yes },
  demo "313-negligent-danger" "Die Überschwemmung wird vorsätzlich herbeigeführt, die Gefahr fahrlässig verursacht." { flood with dangerIntent := .no, dangerNegligent := .yes },
  demo "313-fully-negligent" "Die Überschwemmung und die Gefahr werden fahrlässig verursacht." { flood with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes },
  demo "313-no-danger" "Die Überschwemmung gefährdet niemanden." { flood with dangerLife := .no },
  demo "314-water" "Der Täter vergiftet das Wasser eines Brunnens." poison,
  demo "314-goods-admixture" "Der Täter mischt Lebensmitteln im Handel gesundheitsschädliche Stoffe bei." { poison with waterSource := .no, goodsForSale := .yes, poisons := .no, admixes := .yes },
  demo "314-sale" "Der Täter verkauft vergiftete Lebensmittel." { poison with waterSource := .no, goodsForSale := .yes, poisons := .no, sellsPoisoned := .yes },
  demo "314-harm" "Die Vergiftung verursacht eine schwere Gesundheitsschädigung." { poison with severeHarm := .yes },
  demo "314-death" "Die Vergiftung führt leichtfertig verursacht zum Tod." (death poison),
  demo "314-less" "Die Vergiftung ist ein minder schwerer Fall." { poison with lessSevere := .yes },
  demo "314-no-act" "Das Wasser wird weder vergiftet noch mit schädlichen Stoffen versetzt." { poison with poisons := .no },
  demo "314-not-public" "Der vergiftete Gegenstand ist weder Trinkwasser noch zum öffentlichen Verkauf bestimmt." { poison with waterSource := .no },
  demo "314a-nuclear-abandoned" "Der Täter gibt die weitere Ausführung der Kernexplosion freiwillig auf." { nuc with voluntary := .yes, abandoned := .yes },
  demo "314a-not-voluntary" "Der Täter gibt auf, weil die Polizei eintrifft." { nuc with abandoned := .yes },
  demo "314a-person-averted" "Der Täter wendet die Strahlengefahr freiwillig ab." { rad with voluntary := .yes, dangerAverted := .yes },
  demo "314a-avert-before-damage" "Der Täter wendet die Explosionsgefahr freiwillig ab, bevor ein erheblicher Schaden entsteht." { boom with voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes },
  demo "314a-after-damage" "Die Gefahr wird erst abgewendet, nachdem ein erheblicher Schaden entstanden ist." { boom with voluntary := .yes, dangerAverted := .yes },
  demo "314a-by-others-effort" "Dritte wenden die Gefahr ab; der Täter hat sich freiwillig und ernsthaft darum bemüht." { boom with voluntary := .yes, avertedByOthers := .yes, seriousEffort := .yes, beforeDamage := .yes },
  demo "314a-no-effort" "Dritte wenden die Gefahr ab; der Täter hat sich nicht ernsthaft bemüht." { boom with voluntary := .yes, avertedByOthers := .yes, beforeDamage := .yes },
  demo "314a-negligent-explosion" "Der Täter wendet die Gefahr einer fahrlässigen Explosion freiwillig ab, bevor ein erheblicher Schaden entsteht." { boom with intent := .no, actNegligent := .yes, dangerIntent := .no, dangerNegligent := .yes, voluntary := .yes, dangerAverted := .yes, beforeDamage := .yes },
  demo "314a-preparation-abandoned" "Der Täter gibt die Vorbereitung freiwillig auf." { prep with voluntary := .yes, abandoned := .yes }
]

end Examples

def package : Package := ⟨"public-danger",
  "Explosion, ionisierende Strahlen, kerntechnische Anlagen, Überschwemmung, Vergiftung und tätige Reue nach §§ 307 bis 314a StGB",
  Examples.cases⟩

end GermanLegalLean.StGB.PublicDanger
