import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.BodilyHarmDetails

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-bodily-harm`. -/
def bodilyHarmSource := "stgb.223.1.bodily-harm-basic"
def physicallyMaltreatedSource := "stgb.223.1.1.physically-maltreated"
def damagesHealthSource := "stgb.223.1.2.damages-health"
def bodilyHarmAttemptSource := "stgb.223.2.attempt-punishable"
def dangerousBodilyHarmSource := "stgb.224.1.dangerous-bodily-harm-punishment"
def poisonSource := "stgb.224.1.1.by-poison-or-harmful-substances"
def weaponOrToolSource := "stgb.224.1.2.by-weapon-or-dangerous-tool"
def insidiousAttackSource := "stgb.224.1.3.by-insidious-attack"
def jointlyWithAnotherSource := "stgb.224.1.4.jointly-with-another-participant"
def lifeEndangeringTreatmentSource := "stgb.224.1.5.by-life-endangering-treatment"
def dangerousAttemptSource := "stgb.224.2.attempt-punishable"
def mistreatmentProtectedSource := "stgb.225.1.mistreatment-of-protected-person-punishment"
def victimUnder18Source := "stgb.225.1.under-eighteen"
def victimDefencelessSource := "stgb.225.1.defenceless-through-frailty-or-illness"
def careOrCustodySource := "stgb.225.1.1.under-care-or-custody"
def householdSource := "stgb.225.1.2.belongs-to-household"
def handedOverSource := "stgb.225.1.3.handed-over-by-care-obligor"
def subordinateSource := "stgb.225.1.4.subordinate-in-service-or-work"
def tormentsOrRoughSource := "stgb.225.1.torments-or-roughly-maltreats"
def maliciousNeglectSource := "stgb.225.1.malicious-neglect-damages-health"
def mistreatmentAttemptSource := "stgb.225.2.attempt-punishable"
def protectedDangerSource := "stgb.225.3.death-or-serious-health-danger-increase"
def protectedDangerNr1Source := "stgb.225.3.1.danger-of-death-or-serious-health-damage"
def protectedDangerNr2Source := "stgb.225.3.2.danger-of-significant-developmental-damage"
def protectedLessSeriousSource := "stgb.225.4.less-serious-cases"
def seriousBodilyHarmSource := "stgb.226.1.serious-bodily-harm-punishment"
def seriousNr1Source := "stgb.226.1.1.loss-of-sight-hearing-speech-or-fertility"
def seriousNr2Source := "stgb.226.1.2.loss-or-permanent-nonuse-of-important-limb"
def seriousNr3Source := "stgb.226.1.3.significant-disfigurement-or-decline"
def seriousAbs2Source := "stgb.226.2.intentional-or-knowing-consequence"
def seriousAbs3Source := "stgb.226.3.less-serious-cases"
def deathResultSource := "stgb.227.1.bodily-harm-causing-death-punishment"
def deathOfInjuredSource := "stgb.227.1.death-of-injured-person"
def consequenceNegligenceSource := "stgb.18.1.aggravated-consequence-requires-at-least-negligence"
def deathLessSeriousSource := "stgb.227.2.less-serious-case"
def consentSource := "stgb.228.1.consent-not-unlawful-unless-contra-bonos-mores"
def withConsentSource := "stgb.228.1.with-consent-of-injured-person"
def contraryGoodMoralsSource := "stgb.228.1.contra-bonos-mores"

structure Facts where
  actSubject : String := "Tat T"
  actAt : Tick := 10
  asOf : Tick := 20
  physicallyMaltreated : Evidence := .unknown
  damagesHealth : Evidence := .unknown
  byPoisonOrOtherHarmfulSubstances : Evidence := .unknown
  byWeaponOrDangerousTool : Evidence := .unknown
  byInsidiousAttack : Evidence := .unknown
  jointlyWithAnotherParticipant : Evidence := .unknown
  byLifeEndangeringTreatment : Evidence := .unknown
  victimUnder18 : Evidence := .unknown
  victimDefencelessThroughFrailtyOrIllness : Evidence := .unknown
  underCareOrCustody : Evidence := .unknown
  belongsToHousehold : Evidence := .unknown
  handedOverToHisPowerByCareObligor : Evidence := .unknown
  subordinateInServiceOrWorkRelation : Evidence := .unknown
  tormentsOrRoughlyMaltreats : Evidence := .unknown
  maliciousNeglectOfCareDutyDamagesHealth : Evidence := .unknown
  losesSightHearingSpeechOrFertility : Evidence := .unknown
  losesOrPermanentlyCannotUseImportantLimb : Evidence := .unknown
  significantlyDisfiguredOrDeclines : Evidence := .unknown
  causesDeathOfInjuredPerson : Evidence := .unknown
  negligentAtLeastRegardingDeath : Evidence := .unknown
  withConsentOfInjuredPerson : Evidence := .unknown
  contraryToGoodMorals : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | bodilyHarm
  | dangerousBodilyHarm
  | mistreatmentOfProtectedPerson
  | seriousBodilyHarm
  | bodilyHarmCausingDeath
  | notUnlawfulByConsent
  deriving Repr

def Outcome.text : Outcome → String
  | .bodilyHarm =>
      "Körperverletzung (§ 223 Abs. 1): Wer eine andere Person körperlich mißhandelt oder an der Gesundheit schädigt, wird mit Freiheitsstrafe bis zu fünf Jahren oder mit Geldstrafe bestraft."
  | .dangerousBodilyHarm =>
      "Gefährliche Körperverletzung (§ 224 Abs. 1): Wer die Körperverletzung durch Beibringung von Gift oder anderen gesundheitsschädlichen Stoffen, mittels einer Waffe oder eines anderen gefährlichen Werkzeugs, mittels eines hinterlistigen Überfalls, mit einem anderen Beteiligten gemeinschaftlich oder mittels einer das Leben gefährdenden Behandlung begeht, wird mit Freiheitsstrafe von sechs Monaten bis zu zehn Jahren, in minder schweren Fällen mit Freiheitsstrafe von drei Monaten bis zu fünf Jahren bestraft."
  | .mistreatmentOfProtectedPerson =>
      "Mißhandlung von Schutzbefohlenen (§ 225 Abs. 1): Wer eine Person unter achtzehn Jahren oder eine wegen Gebrechlichkeit oder Krankheit wehrlose Person, die seiner Fürsorge oder Obhut untersteht, seinem Hausstand angehört, von dem Fürsorgepflichtigen seiner Gewalt überlassen worden oder ihm im Rahmen eines Dienst- oder Arbeitsverhältnisses untergeordnet ist, quält oder roh mißhandelt, oder wer durch böswillige Vernachlässigung seiner Pflicht, für sie zu sorgen, sie an der Gesundheit schädigt, wird mit Freiheitsstrafe von sechs Monaten bis zu zehn Jahren bestraft; die Verschärfung des Absatzes 3 und die Milderung des Absatzes 4 werden in diesem Zweig nicht gesondert ausgewiesen."
  | .seriousBodilyHarm =>
      "Schwere Körperverletzung (§ 226 Abs. 1): Hat die Körperverletzung zur Folge, daß die verletzte Person das Sehvermögen auf einem Auge oder beiden Augen, das Gehör, das Sprechvermögen oder die Fortpflanzungsfähigkeit verliert, ein wichtiges Glied des Körpers verliert oder dauernd nicht mehr gebrauchen kann oder in erheblicher Weise dauernd entstellt wird oder in Siechtum, Lähmung oder geistige Krankheit oder Behinderung verfällt, so ist die Strafe Freiheitsstrafe von einem Jahr bis zu zehn Jahren; die Absätze 2 und 3 werden in diesem Zweig nicht gesondert ausgewiesen."
  | .bodilyHarmCausingDeath =>
      "Körperverletzung mit Todesfolge (§ 227 Abs. 1): Verursacht der Täter durch die Körperverletzung (§§ 223 bis 226a) den Tod der verletzten Person, so ist die Strafe Freiheitsstrafe nicht unter drei Jahren; nach § 18 setzt die schwerere Strafe voraus, dass dem Täter hinsichtlich der Todesfolge wenigstens Fahrlässigkeit zur Last fällt, und ein minder schwerer Fall (§ 227 Abs. 2) wird in diesem Zweig nicht gesondert ausgewiesen."
  | .notUnlawfulByConsent =>
      "Einwilligung (§ 228): Wer eine Körperverletzung mit Einwilligung der verletzten Person vornimmt, handelt nur dann rechtswidrig, wenn die Tat trotz der Einwilligung gegen die guten Sitten verstößt; bei festgestellter Einwilligung und festgestelltem Fehlen eines solchen Verstoßes ist die Tat nicht rechtswidrig."

/-- Grundtat-Guard des § 223: körperliche Mißhandlung oder Gesundheitsschädigung. -/
def bodilyHarmGuard (facts : Facts) : Guard :=
  .any [
    .fact "Eine andere Person wird körperlich mißhandelt" facts.physicallyMaltreated [physicallyMaltreatedSource],
    .fact "Eine andere Person wird an der Gesundheit geschädigt" facts.damagesHealth [damagesHealthSource] ]

/-- Begehungs-Guard des § 224 Abs. 1 Nr. 1 bis 5: je Nummer eine eigene Feststellung. -/
def dangerousMeansGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die Körperverletzung wird durch Beibringung von Gift oder anderen gesundheitsschädlichen Stoffen begangen"
      facts.byPoisonOrOtherHarmfulSubstances [poisonSource],
    .fact "Die Körperverletzung wird mittels einer Waffe oder eines anderen gefährlichen Werkzeugs begangen"
      facts.byWeaponOrDangerousTool [weaponOrToolSource],
    .fact "Die Körperverletzung wird mittels eines hinterlistigen Überfalls begangen"
      facts.byInsidiousAttack [insidiousAttackSource],
    .fact "Die Körperverletzung wird mit einem anderen Beteiligten gemeinschaftlich begangen"
      facts.jointlyWithAnotherParticipant [jointlyWithAnotherSource],
    .fact "Die Körperverletzung wird mittels einer das Leben gefährdenden Behandlung begangen"
      facts.byLifeEndangeringTreatment [lifeEndangeringTreatmentSource] ]

/-- Opfer-Guard des § 225 Abs. 1: Person unter achtzehn Jahren oder wegen
    Gebrechlichkeit oder Krankheit wehrlose Person. -/
def protectedVictimGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die verletzte Person ist unter achtzehn Jahren" facts.victimUnder18 [victimUnder18Source],
    .fact "Die verletzte Person ist wegen Gebrechlichkeit oder Krankheit wehrlos"
      facts.victimDefencelessThroughFrailtyOrIllness [victimDefencelessSource] ]

/-- Beziehungs-Guard des § 225 Abs. 1 Nr. 1 bis 4: je Nummer eine eigene Feststellung. -/
def protectionRelationGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die schutzbefohlene Person untersteht der Fürsorge oder Obhut des Täters"
      facts.underCareOrCustody [careOrCustodySource],
    .fact "Die schutzbefohlene Person gehört dem Hausstand des Täters an"
      facts.belongsToHousehold [householdSource],
    .fact "Die schutzbefohlene Person ist von dem Fürsorgepflichtigen der Gewalt des Täters überlassen worden"
      facts.handedOverToHisPowerByCareObligor [handedOverSource],
    .fact "Die schutzbefohlene Person ist dem Täter im Rahmen eines Dienst- oder Arbeitsverhältnisses untergeordnet"
      facts.subordinateInServiceOrWorkRelation [subordinateSource] ]

/-- Tat-Guard des § 225 Abs. 1: Quälen oder rohe Mißhandlung oder böswillige
    Vernachlässigung der Sorgepflicht mit Gesundheitsschädigung. -/
def protectedMistreatmentGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die schutzbefohlene Person wird gequält oder roh mißhandelt"
      facts.tormentsOrRoughlyMaltreats [tormentsOrRoughSource],
    .fact "Die schutzbefohlene Person wird durch böswillige Vernachlässigung der Pflicht, für sie zu sorgen, an der Gesundheit geschädigt"
      facts.maliciousNeglectOfCareDutyDamagesHealth [maliciousNeglectSource] ]

/-- Erfolgs-Guard des § 226 Abs. 1 Nr. 1 bis 3: je Nummer eine zusammengefasste Feststellung. -/
def seriousResultGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die verletzte Person verliert das Sehvermögen auf einem Auge oder beiden Augen, das Gehör, das Sprechvermögen oder die Fortpflanzungsfähigkeit"
      facts.losesSightHearingSpeechOrFertility [seriousNr1Source],
    .fact "Die verletzte Person verliert ein wichtiges Glied des Körpers oder kann es dauernd nicht mehr gebrauchen"
      facts.losesOrPermanentlyCannotUseImportantLimb [seriousNr2Source],
    .fact "Die verletzte Person wird in erheblicher Weise dauernd entstellt oder verfällt in Siechtum, Lähmung oder geistige Krankheit oder Behinderung"
      facts.significantlyDisfiguredOrDeclines [seriousNr3Source] ]

/-- Rechtfertigungs-Guard des § 228: Grundtat mit Einwilligung und ohne
    festgestellten Verstoß gegen die guten Sitten. -/
def consentJustificationGuard (facts : Facts) : Guard :=
  .all [bodilyHarmGuard facts,
    .fact "Die Körperverletzung wird mit Einwilligung der verletzten Person vorgenommen"
      facts.withConsentOfInjuredPerson [withConsentSource],
    .deny (.fact "Die Tat verstößt trotz der Einwilligung gegen die guten Sitten"
      facts.contraryToGoodMorals [contraryGoodMoralsSource])]

def grundtatSources : List String := [physicallyMaltreatedSource, damagesHealthSource]
def consentSources : List String := [withConsentSource, contraryGoodMoralsSource]
def dangerousSources : List String := [
  poisonSource, weaponOrToolSource, insidiousAttackSource, jointlyWithAnotherSource,
  lifeEndangeringTreatmentSource]
def seriousSources : List String := [seriousNr1Source, seriousNr2Source, seriousNr3Source]
def protectedSources : List String := [
  victimUnder18Source, victimDefencelessSource, careOrCustodySource, householdSource,
  handedOverSource, subordinateSource, tormentsOrRoughSource, maliciousNeglectSource]

def bodilyHarmRule (facts : Facts) : Branch Outcome :=
  ⟨"bodily-harm-details", [bodilyHarmSource, bodilyHarmAttemptSource] ++ grundtatSources ++ consentSources,
    facts.actSubject, .bodilyHarm,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, bodilyHarmGuard facts,
      .deny (consentJustificationGuard facts)], some facts.actAt⟩

def dangerousBodilyHarmRule (facts : Facts) : Branch Outcome :=
  ⟨"dangerous-bodily-harm",
    [dangerousBodilyHarmSource, dangerousAttemptSource] ++ grundtatSources ++ consentSources ++ dangerousSources,
    facts.actSubject, .dangerousBodilyHarm,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, bodilyHarmGuard facts,
      .deny (consentJustificationGuard facts), dangerousMeansGuard facts], some facts.actAt⟩

def mistreatmentOfProtectedPersonRule (facts : Facts) : Branch Outcome :=
  ⟨"mistreatment-of-protected-person",
    [mistreatmentProtectedSource, mistreatmentAttemptSource, protectedDangerSource,
      protectedDangerNr1Source, protectedDangerNr2Source, protectedLessSeriousSource] ++
      grundtatSources ++ consentSources ++ protectedSources,
    facts.actSubject, .mistreatmentOfProtectedPerson,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, protectedVictimGuard facts,
      protectionRelationGuard facts, protectedMistreatmentGuard facts,
      .deny (consentJustificationGuard facts)], some facts.actAt⟩

def seriousBodilyHarmRule (facts : Facts) : Branch Outcome :=
  ⟨"serious-bodily-harm",
    [seriousBodilyHarmSource, seriousAbs2Source, seriousAbs3Source] ++ grundtatSources ++ consentSources ++ seriousSources,
    facts.actSubject, .seriousBodilyHarm,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, bodilyHarmGuard facts,
      .deny (consentJustificationGuard facts), seriousResultGuard facts], some facts.actAt⟩

def bodilyHarmCausingDeathRule (facts : Facts) : Branch Outcome :=
  ⟨"bodily-harm-causing-death",
    [deathResultSource, deathOfInjuredSource, consequenceNegligenceSource, deathLessSeriousSource] ++
      grundtatSources ++ consentSources,
    facts.actSubject, .bodilyHarmCausingDeath,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, bodilyHarmGuard facts,
      .deny (consentJustificationGuard facts),
      .fact "Der Täter verursacht durch die Körperverletzung den Tod der verletzten Person"
        facts.causesDeathOfInjuredPerson [deathOfInjuredSource],
      .fact "Dem Täter fällt hinsichtlich der Todesfolge wenigstens Fahrlässigkeit zur Last"
        facts.negligentAtLeastRegardingDeath [consequenceNegligenceSource]], some facts.actAt⟩

def consentNotUnlawfulRule (facts : Facts) : Branch Outcome :=
  ⟨"not-unlawful-by-consent", [consentSource] ++ grundtatSources ++ consentSources,
    facts.actSubject, .notUnlawfulByConsent,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, consentJustificationGuard facts],
    some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  bodilyHarmRule facts, dangerousBodilyHarmRule facts, mistreatmentOfProtectedPersonRule facts,
  seriousBodilyHarmRule facts, bodilyHarmCausingDeathRule facts, consentNotUnlawfulRule facts ]

private def base : Facts := {
  physicallyMaltreated := .yes
  damagesHealth := .no
  byPoisonOrOtherHarmfulSubstances := .no
  byWeaponOrDangerousTool := .no
  byInsidiousAttack := .no
  jointlyWithAnotherParticipant := .no
  byLifeEndangeringTreatment := .no
  victimUnder18 := .no
  victimDefencelessThroughFrailtyOrIllness := .no
  underCareOrCustody := .no
  belongsToHousehold := .no
  handedOverToHisPowerByCareObligor := .no
  subordinateInServiceOrWorkRelation := .no
  tormentsOrRoughlyMaltreats := .no
  maliciousNeglectOfCareDutyDamagesHealth := .no
  losesSightHearingSpeechOrFertility := .no
  losesOrPermanentlyCannotUseImportantLimb := .no
  significantlyDisfiguredOrDeclines := .no
  causesDeathOfInjuredPerson := .no
  negligentAtLeastRegardingDeath := .no
  withConsentOfInjuredPerson := .no
  contraryToGoodMorals := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem bodilyHarmCases :
    (bodilyHarmRule base).supported = true ∧
    (bodilyHarmRule { base with physicallyMaltreated := .no, damagesHealth := .yes }).supported = true ∧
    (bodilyHarmRule { base with physicallyMaltreated := .no }).supported = false ∧
    openBranch (bodilyHarmRule { base with physicallyMaltreated := .unknown }) = true ∧
    (dangerousBodilyHarmRule base).supported = false ∧
    (seriousBodilyHarmRule base).supported = false ∧
    (mistreatmentOfProtectedPersonRule base).supported = false ∧
    (bodilyHarmCausingDeathRule base).supported = false ∧
    (consentNotUnlawfulRule base).supported = false := by
  decide

theorem dangerousCases :
    (dangerousBodilyHarmRule { base with byPoisonOrOtherHarmfulSubstances := .yes }).supported = true ∧
    (dangerousBodilyHarmRule { base with byWeaponOrDangerousTool := .yes }).supported = true ∧
    (dangerousBodilyHarmRule { base with byInsidiousAttack := .yes }).supported = true ∧
    (dangerousBodilyHarmRule { base with jointlyWithAnotherParticipant := .yes }).supported = true ∧
    (dangerousBodilyHarmRule { base with byLifeEndangeringTreatment := .yes }).supported = true ∧
    (bodilyHarmRule { base with byPoisonOrOtherHarmfulSubstances := .yes }).supported = true ∧
    (dangerousBodilyHarmRule { base with byPoisonOrOtherHarmfulSubstances := .yes, physicallyMaltreated := .no }).supported = false ∧
    openBranch (dangerousBodilyHarmRule { base with byPoisonOrOtherHarmfulSubstances := .unknown }) = true := by
  decide

theorem protectedAndSeriousCases :
    (mistreatmentOfProtectedPersonRule { base with victimUnder18 := .yes, underCareOrCustody := .yes, tormentsOrRoughlyMaltreats := .yes }).supported = true ∧
    (mistreatmentOfProtectedPersonRule { base with victimUnder18 := .yes, belongsToHousehold := .yes, tormentsOrRoughlyMaltreats := .yes }).supported = true ∧
    (mistreatmentOfProtectedPersonRule { base with victimDefencelessThroughFrailtyOrIllness := .yes, handedOverToHisPowerByCareObligor := .yes, tormentsOrRoughlyMaltreats := .yes }).supported = true ∧
    (mistreatmentOfProtectedPersonRule { base with victimDefencelessThroughFrailtyOrIllness := .yes, subordinateInServiceOrWorkRelation := .yes, maliciousNeglectOfCareDutyDamagesHealth := .yes }).supported = true ∧
    (mistreatmentOfProtectedPersonRule { base with underCareOrCustody := .yes, tormentsOrRoughlyMaltreats := .yes }).supported = false ∧
    openBranch (mistreatmentOfProtectedPersonRule { base with victimUnder18 := .unknown, underCareOrCustody := .yes, tormentsOrRoughlyMaltreats := .yes }) = true ∧
    (seriousBodilyHarmRule { base with losesSightHearingSpeechOrFertility := .yes }).supported = true ∧
    (seriousBodilyHarmRule { base with losesOrPermanentlyCannotUseImportantLimb := .yes }).supported = true ∧
    (seriousBodilyHarmRule { base with significantlyDisfiguredOrDeclines := .yes }).supported = true ∧
    (seriousBodilyHarmRule { base with losesSightHearingSpeechOrFertility := .yes, physicallyMaltreated := .no }).supported = false := by
  decide

theorem deathAndConsentCases :
    (bodilyHarmCausingDeathRule { base with causesDeathOfInjuredPerson := .yes, negligentAtLeastRegardingDeath := .yes }).supported = true ∧
    (bodilyHarmCausingDeathRule { base with causesDeathOfInjuredPerson := .yes }).supported = false ∧
    openBranch (bodilyHarmCausingDeathRule { base with causesDeathOfInjuredPerson := .yes, negligentAtLeastRegardingDeath := .unknown }) = true ∧
    (consentNotUnlawfulRule { base with withConsentOfInjuredPerson := .yes }).supported = true ∧
    (bodilyHarmRule { base with withConsentOfInjuredPerson := .yes }).supported = false ∧
    (dangerousBodilyHarmRule { base with byPoisonOrOtherHarmfulSubstances := .yes, withConsentOfInjuredPerson := .yes }).supported = false ∧
    (consentNotUnlawfulRule { base with withConsentOfInjuredPerson := .yes, contraryToGoodMorals := .yes }).supported = false ∧
    (bodilyHarmRule { base with withConsentOfInjuredPerson := .yes, contraryToGoodMorals := .yes }).supported = true ∧
    openBranch (consentNotUnlawfulRule { base with withConsentOfInjuredPerson := .unknown }) = true ∧
    openBranch (bodilyHarmRule { base with withConsentOfInjuredPerson := .unknown }) = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "bodily-harm-details"
  title := "Körperverletzung, gefährliche und schwere Körperverletzung, Körperverletzung mit Todesfolge und Einwilligung (§§ 223–228 StGB)"
  cases := [
    exampleCase "bh-bodily-harm-basic" "Eine andere Person wird körperlich mißhandelt; eine Schädigung der Gesundheit, ein Begehungsmittel des § 224, eine Schutzbefohlenenlage, ein Erfolg des § 226, eine Todesfolge und eine Einwilligung liegen nicht vor." base,
    exampleCase "bh-bodily-harm-health-only" "Eine andere Person wird nicht körperlich mißhandelt, aber an der Gesundheit geschädigt; die übrigen Qualifikations- und Rechtfertigungsfeststellungen der Basis liegen nicht vor." { base with physicallyMaltreated := .no, damagesHealth := .yes },
    exampleCase "bh-no-bodily-harm" "Eine andere Person wird weder körperlich mißhandelt noch an der Gesundheit geschädigt; die übrigen Feststellungen der Basis liegen nicht vor." { base with physicallyMaltreated := .no },
    exampleCase "bh-bodily-harm-open" "Ob eine andere Person körperlich mißhandelt wird, ist ungeklärt; eine Schädigung der Gesundheit und eine Einwilligung liegen nicht vor." { base with physicallyMaltreated := .unknown },
    exampleCase "bh-dangerous-poison" "Die Körperverletzung wird durch Beibringung von Gift oder anderen gesundheitsschädlichen Stoffen begangen; die übrigen Begehungsmittel des § 224 und eine Einwilligung liegen nicht vor." { base with byPoisonOrOtherHarmfulSubstances := .yes },
    exampleCase "bh-dangerous-weapon" "Die Körperverletzung wird mittels einer Waffe oder eines anderen gefährlichen Werkzeugs begangen; die übrigen Begehungsmittel des § 224 und eine Einwilligung liegen nicht vor." { base with byWeaponOrDangerousTool := .yes },
    exampleCase "bh-dangerous-insidious-attack" "Die Körperverletzung wird mittels eines hinterlistigen Überfalls begangen; die übrigen Begehungsmittel des § 224 und eine Einwilligung liegen nicht vor." { base with byInsidiousAttack := .yes },
    exampleCase "bh-dangerous-jointly" "Die Körperverletzung wird mit einem anderen Beteiligten gemeinschaftlich begangen; die übrigen Begehungsmittel des § 224 und eine Einwilligung liegen nicht vor." { base with jointlyWithAnotherParticipant := .yes },
    exampleCase "bh-dangerous-life-endangering-treatment" "Die Körperverletzung wird mittels einer das Leben gefährdenden Behandlung begangen; die übrigen Begehungsmittel des § 224 und eine Einwilligung liegen nicht vor." { base with byLifeEndangeringTreatment := .yes },
    exampleCase "bh-protected-tormented-under-care" "Eine Person unter achtzehn Jahren untersteht der Fürsorge oder Obhut des Täters und wird von ihm gequält oder roh mißhandelt; eine Einwilligung liegt nicht vor." { base with victimUnder18 := .yes, underCareOrCustody := .yes, tormentsOrRoughlyMaltreats := .yes },
    exampleCase "bh-protected-household" "Eine Person unter achtzehn Jahren gehört dem Hausstand des Täters an und wird von ihm roh mißhandelt; eine Einwilligung liegt nicht vor." { base with victimUnder18 := .yes, belongsToHousehold := .yes, tormentsOrRoughlyMaltreats := .yes },
    exampleCase "bh-protected-handed-over" "Eine wegen Gebrechlichkeit oder Krankheit wehrlose Person ist von dem Fürsorgepflichtigen der Gewalt des Täters überlassen worden und wird von ihm gequält oder roh mißhandelt; eine Einwilligung liegt nicht vor." { base with victimDefencelessThroughFrailtyOrIllness := .yes, handedOverToHisPowerByCareObligor := .yes, tormentsOrRoughlyMaltreats := .yes },
    exampleCase "bh-protected-neglected" "Eine wegen Gebrechlichkeit oder Krankheit wehrlose Person ist dem Täter im Rahmen eines Dienst- oder Arbeitsverhältnisses untergeordnet und wird durch böswillige Vernachlässigung seiner Sorgepflicht an der Gesundheit geschädigt; eine Einwilligung liegt nicht vor." { base with victimDefencelessThroughFrailtyOrIllness := .yes, subordinateInServiceOrWorkRelation := .yes, maliciousNeglectOfCareDutyDamagesHealth := .yes },
    exampleCase "bh-mistreatment-not-protected" "Eine Person wird gequält oder roh mißhandelt und untersteht der Fürsorge oder Obhut des Täters; sie ist aber weder unter achtzehn Jahren noch wegen Gebrechlichkeit oder Krankheit wehrlos." { base with underCareOrCustody := .yes, tormentsOrRoughlyMaltreats := .yes },
    exampleCase "bh-serious-loss-of-sight" "Die Körperverletzung hat zur Folge, daß die verletzte Person das Sehvermögen auf einem Auge verliert; ein Erfolg nach Nummer 2 oder 3 und eine Einwilligung liegen nicht vor." { base with losesSightHearingSpeechOrFertility := .yes },
    exampleCase "bh-serious-important-limb" "Die Körperverletzung hat zur Folge, daß die verletzte Person ein wichtiges Glied des Körpers verliert oder dauernd nicht mehr gebrauchen kann; ein Erfolg nach Nummer 1 oder 3 und eine Einwilligung liegen nicht vor." { base with losesOrPermanentlyCannotUseImportantLimb := .yes },
    exampleCase "bh-serious-disfigurement-or-decline" "Die Körperverletzung hat zur Folge, daß die verletzte Person in erheblicher Weise dauernd entstellt wird oder in Siechtum, Lähmung oder geistige Krankheit oder Behinderung verfällt; ein Erfolg nach Nummer 1 oder 2 und eine Einwilligung liegen nicht vor." { base with significantlyDisfiguredOrDeclines := .yes },
    exampleCase "bh-death-result-with-negligence" "Der Täter verursacht durch die Körperverletzung den Tod der verletzten Person, und ihm fällt hinsichtlich der Todesfolge wenigstens Fahrlässigkeit zur Last; eine Einwilligung liegt nicht vor." { base with causesDeathOfInjuredPerson := .yes, negligentAtLeastRegardingDeath := .yes },
    exampleCase "bh-death-result-without-negligence" "Der Täter verursacht durch die Körperverletzung den Tod der verletzten Person; Fahrlässigkeit hinsichtlich der Todesfolge liegt ausdrücklich nicht vor." { base with causesDeathOfInjuredPerson := .yes },
    exampleCase "bh-death-result-negligence-open" "Der Täter verursacht durch die Körperverletzung den Tod der verletzten Person; ob ihm hinsichtlich der Todesfolge wenigstens Fahrlässigkeit zur Last fällt, ist ungeklärt." { base with causesDeathOfInjuredPerson := .yes, negligentAtLeastRegardingDeath := .unknown },
    exampleCase "bh-consent-not-unlawful" "Eine andere Person wird körperlich mißhandelt; die Tat geschieht mit Einwilligung der verletzten Person, und ein Verstoß gegen die guten Sitten liegt nicht vor." { base with withConsentOfInjuredPerson := .yes },
    exampleCase "bh-consent-contrary-to-good-morals" "Eine andere Person wird körperlich mißhandelt; die Tat geschieht mit Einwilligung der verletzten Person, verstößt aber trotz der Einwilligung gegen die guten Sitten." { base with withConsentOfInjuredPerson := .yes, contraryToGoodMorals := .yes },
    exampleCase "bh-consent-open" "Eine andere Person wird körperlich mißhandelt, und ein Verstoß gegen die guten Sitten liegt nicht vor; ob die Einwilligung der verletzten Person vorliegt, ist ungeklärt." { base with withConsentOfInjuredPerson := .unknown }] }

end GermanLegalLean.StGB.BodilyHarmDetails
