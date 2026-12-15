import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.Sentencing

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-sentencing`. -/
def guiltBasisSource := "stgb.46.1.guilt-basis-and-future-effects"
def weighingSource := "stgb.46.2.weighing-and-circumstances-catalogue"
def doubleCountingSource := "stgb.46.3.tatbestand-features-not-counted-again"
def settlementSource := "stgb.46a.1.settlement-or-compensation-mitigation-or-waiver"
def crownDisclosureSource := "stgb.46b.1.voluntary-disclosure-aiding-detection-or-prevention"
def crownFactorsSource := "stgb.46b.2.crown-decision-factors"
def crownExclusionSource := "stgb.46b.3.mitigation-excluded-after-opening-main-proceedings"
def shortPrisonSource := "stgb.47.1.short-prison-under-six-months-only-exceptionally"
def fineInsteadSource := "stgb.47.2.fine-instead-of-short-prison-and-minimum-conversion"

/-- Keine höhere verwirkte Freiheitsstrafe als ein Jahr (§ 46a). -/
def withinOneYear (months : Nat) : Bool :=
  decide (months ≤ 12)

/-- Keine höhere verwirkte Geldstrafe als dreihundertsechzig Tagessätze (§ 46a). -/
def within360Rates (rates : Nat) : Bool :=
  decide (rates ≤ 360)

/-- Keine verwirkte Freiheitsstrafe von mehr als drei Jahren (§ 46b Abs. 1 Satz 4). -/
def atMostThreeYears (months : Nat) : Bool :=
  decide (months ≤ 36)

/-- Ersatzfreiheitsstrafe an die Stelle lebenslanger Freiheitsstrafe: nicht unter zehn Jahren (§ 46b Abs. 1 Satz 1). -/
def atLeastTenYears (months : Nat) : Bool :=
  decide (120 ≤ months)

/-- Kurze Freiheitsstrafe unter sechs Monaten (§ 47 Abs. 1). -/
def underSixMonths (months : Nat) : Bool :=
  decide (1 ≤ months ∧ months < 6)

/-- Mindestmaß der Geldstrafe bei erhöhtem Mindestmaß: dreißig Tagessätze je Monat (§ 47 Abs. 2 Satz 2). -/
def fineRatesForMonths (months : Nat) : Nat :=
  30 * months

structure Facts where
  actSubject : String := "Strafzumessung S"
  decisionAt : Tick := 20
  asOf : Tick := 20
  /-- Die Schuld des Täters ist festgestellt (§ 46 Abs. 1 Satz 1). -/
  guiltDetermined : Evidence := .unknown
  /-- Die Wirkungen der Strafe für das künftige Leben des Täters sind berücksichtigt (§ 46 Abs. 1 Satz 2). -/
  futureLifeEffectsConsidered : Evidence := .unknown
  /-- Die Umstände für und gegen den Täter sind gegeneinander abgewogen (§ 46 Abs. 2 Satz 1). -/
  circumstancesForAndAgainstWeighed : Evidence := .unknown
  /-- Beweggründe und Ziele, besonders auch rassistische, fremdenfeindliche, antisemitische,
      geschlechtsspezifische, gegen die sexuelle Orientierung gerichtete oder sonstige
      menschenverachtende (§ 46 Abs. 2). -/
  motivesAndGoalsConsidered : Evidence := .unknown
  /-- Die Gesinnung, die aus der Tat spricht, und der bei der Tat aufgewendete Wille (§ 46 Abs. 2). -/
  attitudeAndWillConsidered : Evidence := .unknown
  /-- Das Maß der Pflichtwidrigkeit (§ 46 Abs. 2). -/
  degreeOfDutyViolationConsidered : Evidence := .unknown
  /-- Die Art der Ausführung und die verschuldeten Auswirkungen der Tat (§ 46 Abs. 2). -/
  mannerAndConsequencesConsidered : Evidence := .unknown
  /-- Das Vorleben des Täters, seine persönlichen und wirtschaftlichen Verhältnisse (§ 46 Abs. 2). -/
  priorLifeAndCircumstancesConsidered : Evidence := .unknown
  /-- Das Verhalten nach der Tat, besonders das Bemühen, den Schaden wiedergutzumachen,
      sowie das Bemühen, einen Ausgleich mit dem Verletzten zu erreichen (§ 46 Abs. 2). -/
  postOffenceConductConsidered : Evidence := .unknown
  /-- Ein Umstand ist schon Merkmal des gesetzlichen Tatbestandes (§ 46 Abs. 3). -/
  circumstanceIsStatutoryFeature : Evidence := .unknown
  /-- Bemühen, einen Ausgleich mit dem Verletzten zu erreichen (§ 46a Nr. 1). -/
  settlementEffort : Evidence := .unknown
  /-- Die Tat ist ganz oder zum überwiegenden Teil wiedergutgemacht (§ 46a Nr. 1). -/
  reparationMade : Evidence := .unknown
  /-- Die Wiedergutmachung der Tat ist ernsthaft erstrebt (§ 46a Nr. 1). -/
  reparationSeriouslyStriven : Evidence := .unknown
  /-- Die Schadenswiedergutmachung hat erhebliche persönliche Leistungen oder persönlichen Verzicht erfordert (§ 46a Nr. 2). -/
  significantPersonalPerformanceRequired : Evidence := .unknown
  /-- Das Opfer ist ganz oder zum überwiegenden Teil entschädigt (§ 46a Nr. 2). -/
  victimCompensated : Evidence := .unknown
  /-- Verwirkte Freiheitsstrafe in Monaten, soweit sie für § 46a oder § 46b maßgeblich ist. -/
  verwirktPrisonMonths : Option Nat := none
  /-- Verwirkte Geldstrafe in Tagessätzen (§ 46a). -/
  verwirktDailyRates : Option Nat := none
  /-- Die Tat ist mit im Mindestmaß erhöhter Freiheitsstrafe oder mit lebenslanger Freiheitsstrafe bedroht (§ 46b Abs. 1). -/
  qualifyingOffenceThreatened : Evidence := .unknown
  /-- Freiwilliges Offenbaren des Wissens hat wesentlich dazu beigetragen, dass eine Tat nach
      § 100a Abs. 2 StPO, die mit der eigenen Tat im Zusammenhang steht, aufgedeckt werden konnte (§ 46b Abs. 1 Nr. 1). -/
  voluntaryDisclosureAidedDetection : Evidence := .unknown
  /-- Freiwillige rechtzeitige Offenbarung gegenüber einer Dienststelle, dass eine Tat nach
      § 100a Abs. 2 StPO, die mit der eigenen Tat im Zusammenhang steht und von deren Planung
      der Täter weiß, noch verhindert werden kann (§ 46b Abs. 1 Nr. 2). -/
  voluntaryTimelyDisclosurePreventing : Evidence := .unknown
  /-- Der Täter war an der Tat beteiligt (§ 46b Abs. 1 Satz 3). -/
  participatedInOffence : Evidence := .unknown
  /-- Der Beitrag zur Aufklärung erstreckt sich über den eigenen Tatbeitrag hinaus (§ 46b Abs. 1 Satz 3). -/
  contributionBeyondOwn : Evidence := .unknown
  /-- Die Straftat ist ausschließlich mit lebenslanger Freiheitsstrafe bedroht (§ 46b Abs. 1 Satz 1). -/
  exclusivelyLifeThreatened : Evidence := .unknown
  /-- Die Straftat ist ausschließlich mit zeitiger Freiheitsstrafe bedroht (§ 46b Abs. 1 Satz 4). -/
  exclusivelyTemporaryThreatened : Evidence := .unknown
  /-- Festgesetzte Dauer der an die Stelle lebenslanger Freiheitsstrafe tretenden Freiheitsstrafe in Monaten (§ 46b Abs. 1 Satz 1). -/
  replacementPrisonMonths : Option Nat := none
  /-- Art und Umfang der offenbarten Tatsachen und ihre Bedeutung, Zeitpunkt der Offenbarung,
      Unterstützung der Strafverfolgungsbehörden und Schwere der bezogenen Tat (§ 46b Abs. 2 Nr. 1). -/
  disclosureFactorsConsidered : Evidence := .unknown
  /-- Das Verhältnis der Umstände des Absatzes 2 Nr. 1 zur Schwere der Straftat und Schuld des Täters (§ 46b Abs. 2 Nr. 2). -/
  disclosureRelationConsidered : Evidence := .unknown
  /-- Das Wissen wurde erst offenbart, nachdem die Eröffnung des Hauptverfahrens gegen den Täter beschlossen worden ist (§ 46b Abs. 3). -/
  disclosedOnlyAfterOpeningMainProceedings : Evidence := .unknown
  /-- Festgesetzte Dauer der Freiheitsstrafe in Monaten (§ 47). -/
  imposedPrisonMonths : Option Nat := none
  /-- Besondere Umstände, die in der Tat oder der Persönlichkeit des Täters liegen (§ 47 Abs. 1). -/
  specialCircumstances : Evidence := .unknown
  /-- Die Freiheitsstrafe ist zur Einwirkung auf den Täter unerläßlich (§ 47 Abs. 1). -/
  indispensableForInfluence : Evidence := .unknown
  /-- Die Freiheitsstrafe ist zur Verteidigung der Rechtsordnung unerläßlich (§ 47 Abs. 1). -/
  indispensableForDefence : Evidence := .unknown
  /-- Das Gesetz droht keine Geldstrafe an (§ 47 Abs. 2 Satz 1). -/
  noFineThreatened : Evidence := .unknown
  /-- Eine Freiheitsstrafe von sechs Monaten oder darüber kommt nicht in Betracht (§ 47 Abs. 2 Satz 1). -/
  prisonSixMonthsOrMoreNotConsidered : Evidence := .unknown
  /-- Das Gesetz droht ein erhöhtes Mindestmaß der Freiheitsstrafe an (§ 47 Abs. 2 Satz 2). -/
  increasedMinimumThreatened : Evidence := .unknown
  /-- Angedrohtes Mindestmaß der Freiheitsstrafe in Monaten (§ 47 Abs. 2 Satz 2). -/
  threatenedMinMonths : Option Nat := none
  /-- Mindestmaß der Geldstrafe in Tagessätzen (§ 47 Abs. 2 Satz 2). -/
  fineMinimumDailyRates : Option Nat := none
  deriving Repr

inductive Outcome where
  | guiltIsBasis
  | futureLifeEffects
  | circumstancesWeighed
  | motivesAndGoals
  | attitudeAndWill
  | dutyViolationDegree
  | mannerAndConsequences
  | priorLifeAndCircumstances
  | postOffenceConduct
  | tatbestandFeaturesNotCounted
  | settlementMitigationPossible
  | waiverOfPunishmentPossible
  | crownMitigationPossible
  | crownLifeReplacement
  | crownWaiverPossible
  | crownDecisionFactors
  | crownMitigationExcluded
  | shortPrisonExceptional
  | fineInsteadOfShortPrison
  | fineMinimumFromIncreasedMinimum
  deriving Repr

def Outcome.text : Outcome → String
  | .guiltIsBasis =>
      "Die Schuld des Täters ist die Grundlage für die Zumessung der Strafe (§ 46 Abs. 1 Satz 1)."
  | .futureLifeEffects =>
      "Die Wirkungen, die von der Strafe für das künftige Leben des Täters in der Gesellschaft zu erwarten sind, sind berücksichtigt (§ 46 Abs. 1 Satz 2)."
  | .circumstancesWeighed =>
      "Die Umstände, die für und gegen den Täter sprechen, sind gegeneinander abgewogen (§ 46 Abs. 2 Satz 1)."
  | .motivesAndGoals =>
      "Die Beweggründe und Ziele des Täters, besonders auch rassistische, fremdenfeindliche, antisemitische, geschlechtsspezifische, gegen die sexuelle Orientierung gerichtete oder sonstige menschenverachtende, sind berücksichtigt (§ 46 Abs. 2)."
  | .attitudeAndWill =>
      "Die Gesinnung, die aus der Tat spricht, und der bei der Tat aufgewendete Wille sind berücksichtigt (§ 46 Abs. 2)."
  | .dutyViolationDegree =>
      "Das Maß der Pflichtwidrigkeit ist berücksichtigt (§ 46 Abs. 2)."
  | .mannerAndConsequences =>
      "Die Art der Ausführung und die verschuldeten Auswirkungen der Tat sind berücksichtigt (§ 46 Abs. 2)."
  | .priorLifeAndCircumstances =>
      "Das Vorleben des Täters und seine persönlichen und wirtschaftlichen Verhältnisse sind berücksichtigt (§ 46 Abs. 2)."
  | .postOffenceConduct =>
      "Das Verhalten des Täters nach der Tat, besonders sein Bemühen, den Schaden wiedergutzumachen, sowie sein Bemühen, einen Ausgleich mit dem Verletzten zu erreichen, sind berücksichtigt (§ 46 Abs. 2)."
  | .tatbestandFeaturesNotCounted =>
      "Umstände, die schon Merkmale des gesetzlichen Tatbestandes sind, dürfen bei der Zumessung nicht berücksichtigt werden (§ 46 Abs. 3)."
  | .settlementMitigationPossible =>
      "Das Gericht kann die Strafe nach § 49 Abs. 1 mildern (§ 46a)."
  | .waiverOfPunishmentPossible =>
      "Das Gericht kann von Strafe absehen, wenn keine höhere Strafe als Freiheitsstrafe bis zu einem Jahr oder Geldstrafe bis zu dreihundertsechzig Tagessätzen verwirkt ist (§ 46a)."
  | .crownMitigationPossible =>
      "Das Gericht kann die Strafe nach § 49 Abs. 1 mildern (§ 46b Abs. 1)."
  | .crownLifeReplacement =>
      "An die Stelle ausschließlich angedrohter lebenslanger Freiheitsstrafe tritt eine Freiheitsstrafe nicht unter zehn Jahren (§ 46b Abs. 1 Satz 1)."
  | .crownWaiverPossible =>
      "Anstelle einer Milderung kann das Gericht von Strafe absehen, wenn die Straftat ausschließlich mit zeitiger Freiheitsstrafe bedroht ist und keine Freiheitsstrafe von mehr als drei Jahren verwirkt ist (§ 46b Abs. 1 Satz 4)."
  | .crownDecisionFactors =>
      "Bei der Entscheidung sind Art und Umfang der offenbarten Tatsachen, Zeitpunkt, Unterstützung der Strafverfolgungsbehörden und Schwere der bezogenen Tat sowie ihr Verhältnis zur Schwere der Straftat und Schuld des Täters zu berücksichtigen (§ 46b Abs. 2)."
  | .crownMitigationExcluded =>
      "Milderung und Absehen von Strafe sind ausgeschlossen, weil das Wissen erst nach der beschlossenen Eröffnung des Hauptverfahrens offenbart wurde (§ 46b Abs. 3)."
  | .shortPrisonExceptional =>
      "Eine Freiheitsstrafe unter sechs Monaten ist nur verhängt, wenn besondere Umstände in der Tat oder der Persönlichkeit des Täters sie zur Einwirkung auf den Täter oder zur Verteidigung der Rechtsordnung unerläßlich machen (§ 47 Abs. 1)."
  | .fineInsteadOfShortPrison =>
      "Droht das Gesetz keine Geldstrafe an und kommt eine Freiheitsstrafe von sechs Monaten oder darüber nicht in Betracht, ist eine Geldstrafe zu verhängen, wenn eine Freiheitsstrafe nach Absatz 1 nicht unerläßlich ist (§ 47 Abs. 2 Satz 1)."
  | .fineMinimumFromIncreasedMinimum =>
      "Bei einem erhöhten Mindestmaß bestimmt sich das Mindestmaß der Geldstrafe nach dem Mindestmaß der angedrohten Freiheitsstrafe, wobei dreißig Tagessätze einem Monat Freiheitsstrafe entsprechen (§ 47 Abs. 2 Satz 2)."

def guiltBasisRule (facts : Facts) : Branch Outcome :=
  ⟨"guilt-basis", [guiltBasisSource], facts.actSubject, .guiltIsBasis,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Schuld des Täters ist festgestellt"
        facts.guiltDetermined [guiltBasisSource]], some facts.decisionAt⟩

def futureLifeEffectsRule (facts : Facts) : Branch Outcome :=
  ⟨"future-life-effects", [guiltBasisSource], facts.actSubject, .futureLifeEffects,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Wirkungen der Strafe für das künftige Leben des Täters sind berücksichtigt"
        facts.futureLifeEffectsConsidered [guiltBasisSource]], some facts.decisionAt⟩

def weighingRule (facts : Facts) : Branch Outcome :=
  ⟨"weighing-for-and-against", [weighingSource], facts.actSubject, .circumstancesWeighed,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Die Umstände, die für und gegen den Täter sprechen, sind gegeneinander abgewogen"
        facts.circumstancesForAndAgainstWeighed [weighingSource]], some facts.decisionAt⟩

def motivesRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-motives-goals", [weighingSource], facts.actSubject, .motivesAndGoals,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Beweggründe und Ziele des Täters sind berücksichtigt, auch soweit sie rassistischer, fremdenfeindlicher, antisemitischer, geschlechtsspezifischer, gegen die sexuelle Orientierung gerichteter oder sonstiger menschenverachtender Art sind"
        facts.motivesAndGoalsConsidered [weighingSource]], some facts.decisionAt⟩

def attitudeRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-attitude-will", [weighingSource], facts.actSubject, .attitudeAndWill,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Gesinnung, die aus der Tat spricht, und der bei der Tat aufgewendete Wille sind berücksichtigt"
        facts.attitudeAndWillConsidered [weighingSource]], some facts.decisionAt⟩

def dutyViolationRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-duty-violation", [weighingSource], facts.actSubject, .dutyViolationDegree,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Das Maß der Pflichtwidrigkeit ist berücksichtigt"
        facts.degreeOfDutyViolationConsidered [weighingSource]], some facts.decisionAt⟩

def mannerRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-execution-consequences", [weighingSource], facts.actSubject, .mannerAndConsequences,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Art der Ausführung und verschuldete Auswirkungen der Tat sind berücksichtigt"
        facts.mannerAndConsequencesConsidered [weighingSource]], some facts.decisionAt⟩

def priorLifeRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-prior-life-circumstances", [weighingSource], facts.actSubject, .priorLifeAndCircumstances,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Vorleben des Täters sowie seine persönlichen und wirtschaftlichen Verhältnisse sind berücksichtigt"
        facts.priorLifeAndCircumstancesConsidered [weighingSource]], some facts.decisionAt⟩

def postOffenceRule (facts : Facts) : Branch Outcome :=
  ⟨"catalogue-post-offence-conduct", [weighingSource], facts.actSubject, .postOffenceConduct,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Verhalten nach der Tat, besonders das Bemühen, den Schaden wiedergutzumachen, und das Bemühen, einen Ausgleich mit dem Verletzten zu erreichen, sind berücksichtigt"
        facts.postOffenceConductConsidered [weighingSource]], some facts.decisionAt⟩

def tatbestandFeaturesRule (facts : Facts) : Branch Outcome :=
  ⟨"tatbestand-features-not-counted", [doubleCountingSource], facts.actSubject, .tatbestandFeaturesNotCounted,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Ein Umstand ist schon Merkmal des gesetzlichen Tatbestandes"
        facts.circumstanceIsStatutoryFeature [doubleCountingSource]], some facts.decisionAt⟩

/-- Erster Weg des § 46a Nr. 1: Ausgleichsbemühen und Wiedergutmachung ganz, zum überwiegenden Teil oder ernsthaft erstrebt. -/
def settlementPathGuard (facts : Facts) : Guard :=
  .all [.fact "Der Täter hat sich im Bemühen, einen Ausgleich mit dem Verletzten zu erreichen (Täter-Opfer-Ausgleich), um Ausgleich bemüht"
        facts.settlementEffort [settlementSource],
    .any [.fact "Der Täter hat seine Tat ganz oder zum überwiegenden Teil wiedergutgemacht"
          facts.reparationMade [settlementSource],
      .fact "Der Täter hat die Wiedergutmachung seiner Tat ernsthaft erstrebt"
          facts.reparationSeriouslyStriven [settlementSource]]]

/-- Zweiter Weg des § 46a Nr. 2: erhebliche persönliche Leistungen oder Verzicht und überwiegende Entschädigung des Opfers. -/
def compensationPathGuard (facts : Facts) : Guard :=
  .all [.fact "Die Schadenswiedergutmachung hat von dem Täter erhebliche persönliche Leistungen oder persönlichen Verzicht erfordert"
        facts.significantPersonalPerformanceRequired [settlementSource],
    .fact "Der Täter hat das Opfer ganz oder zum überwiegenden Teil entschädigt"
        facts.victimCompensated [settlementSource]]

def reparationPathGuard (facts : Facts) : Guard :=
  .any [settlementPathGuard facts, compensationPathGuard facts]

def settlementMitigationRule (facts : Facts) : Branch Outcome :=
  ⟨"settlement-mitigation-49", [settlementSource], facts.actSubject, .settlementMitigationPossible,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, reparationPathGuard facts],
    some facts.decisionAt⟩

def settlementWaiverPrisonRule (facts : Facts) : Branch Outcome :=
  ⟨"waiver-prison-up-to-one-year", [settlementSource], facts.actSubject, .waiverOfPunishmentPossible,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, reparationPathGuard facts,
      minMeasureGuard "Keine höhere Strafe als Freiheitsstrafe bis zu einem Jahr ist verwirkt"
        facts.verwirktPrisonMonths withinOneYear [settlementSource]], some facts.decisionAt⟩

def settlementWaiverFineRule (facts : Facts) : Branch Outcome :=
  ⟨"waiver-fine-up-to-360-rates", [settlementSource], facts.actSubject, .waiverOfPunishmentPossible,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, reparationPathGuard facts,
      minMeasureGuard "Keine höhere Strafe als Geldstrafe bis zu dreihundertsechzig Tagessätzen ist verwirkt"
        facts.verwirktDailyRates within360Rates [settlementSource]], some facts.decisionAt⟩

/-- Beitrag über den eigenen Tatbeitrag hinaus, nur erforderlich, wenn der Täter an der Tat beteiligt war (§ 46b Abs. 1 Satz 3). -/
def beyondOwnGuard (facts : Facts) : Guard :=
  .any [.deny (.fact "Der Täter war an der Tat beteiligt"
        facts.participatedInOffence [crownDisclosureSource]),
    .fact "Der Beitrag des Täters zur Aufklärung erstreckt sich über den eigenen Tatbeitrag hinaus"
        facts.contributionBeyondOwn [crownDisclosureSource]]

def crownDetectionGroundGuard (facts : Facts) : Guard :=
  .all [.fact "Die Straftat ist mit einer im Mindestmaß erhöhten Freiheitsstrafe oder mit lebenslanger Freiheitsstrafe bedroht"
        facts.qualifyingOffenceThreatened [crownDisclosureSource],
    .fact "Der Täter hat durch freiwilliges Offenbaren seines Wissens wesentlich dazu beigetragen, dass eine Tat nach § 100a Abs. 2 StPO, die mit seiner Tat im Zusammenhang steht, aufgedeckt werden konnte"
        facts.voluntaryDisclosureAidedDetection [crownDisclosureSource],
    beyondOwnGuard facts]

def crownPreventionGroundGuard (facts : Facts) : Guard :=
  .all [.fact "Die Straftat ist mit einer im Mindestmaß erhöhten Freiheitsstrafe oder mit lebenslanger Freiheitsstrafe bedroht"
        facts.qualifyingOffenceThreatened [crownDisclosureSource],
    .fact "Der Täter hat freiwillig sein Wissen so rechtzeitig einer Dienststelle offenbart, dass eine Tat nach § 100a Abs. 2 StPO, die mit seiner Tat im Zusammenhang steht und von deren Planung er weiß, noch verhindert werden kann"
        facts.voluntaryTimelyDisclosurePreventing [crownDisclosureSource]]

def crownGroundGuard (facts : Facts) : Guard :=
  .any [crownDetectionGroundGuard facts, crownPreventionGroundGuard facts]

def crownExclusionDenyGuard (facts : Facts) : Guard :=
  .deny (.fact "Der Täter hat sein Wissen erst offenbart, nachdem die Eröffnung des Hauptverfahrens gegen ihn beschlossen worden ist"
    facts.disclosedOnlyAfterOpeningMainProceedings [crownExclusionSource])

def crownDetectionRule (facts : Facts) : Branch Outcome :=
  ⟨"crown-detection-mitigation", [crownDisclosureSource, crownExclusionSource], facts.actSubject,
    .crownMitigationPossible,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, crownDetectionGroundGuard facts,
      crownExclusionDenyGuard facts], some facts.decisionAt⟩

def crownPreventionRule (facts : Facts) : Branch Outcome :=
  ⟨"crown-prevention-mitigation", [crownDisclosureSource, crownExclusionSource], facts.actSubject,
    .crownMitigationPossible,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, crownPreventionGroundGuard facts,
      crownExclusionDenyGuard facts], some facts.decisionAt⟩

def crownLifeReplacementRule (facts : Facts) : Branch Outcome :=
  ⟨"crown-life-replacement-ten-years", [crownDisclosureSource, crownExclusionSource], facts.actSubject,
    .crownLifeReplacement,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, crownGroundGuard facts,
      .fact "Die Straftat ist ausschließlich mit lebenslanger Freiheitsstrafe bedroht"
        facts.exclusivelyLifeThreatened [crownDisclosureSource],
      minMeasureGuard "Die an die Stelle tretende Freiheitsstrafe erreicht nicht unter zehn Jahren"
        facts.replacementPrisonMonths atLeastTenYears [crownDisclosureSource],
      crownExclusionDenyGuard facts], some facts.decisionAt⟩

def crownWaiverRule (facts : Facts) : Branch Outcome :=
  ⟨"crown-waiver-up-to-three-years", [crownDisclosureSource, crownExclusionSource], facts.actSubject,
    .crownWaiverPossible,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, crownGroundGuard facts,
      .fact "Die Straftat ist ausschließlich mit zeitiger Freiheitsstrafe bedroht"
        facts.exclusivelyTemporaryThreatened [crownDisclosureSource],
      minMeasureGuard "Der Täter hat keine Freiheitsstrafe von mehr als drei Jahren verwirkt"
        facts.verwirktPrisonMonths atMostThreeYears [crownDisclosureSource],
      crownExclusionDenyGuard facts], some facts.decisionAt⟩

def crownFactorsRule (facts : Facts) : Branch Outcome :=
  ⟨"crown-decision-factors", [crownDisclosureSource, crownFactorsSource], facts.actSubject, .crownDecisionFactors,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf, crownGroundGuard facts,
      .fact "Art und Umfang der offenbarten Tatsachen und ihre Bedeutung für Aufklärung oder Verhinderung, Zeitpunkt der Offenbarung, Ausmaß der Unterstützung der Strafverfolgungsbehörden und Schwere der bezogenen Tat sind berücksichtigt"
        facts.disclosureFactorsConsidered [crownFactorsSource],
      .fact "Das Verhältnis dieser Umstände zur Schwere der Straftat und Schuld des Täters ist berücksichtigt"
        facts.disclosureRelationConsidered [crownFactorsSource]], some facts.decisionAt⟩

def crownExclusionRule (facts : Facts) : Branch Outcome :=
  ⟨"crown-excluded-after-opening", [crownExclusionSource], facts.actSubject, .crownMitigationExcluded,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Der Täter hat sein Wissen erst offenbart, nachdem die Eröffnung des Hauptverfahrens gegen ihn beschlossen worden ist"
        facts.disclosedOnlyAfterOpeningMainProceedings [crownExclusionSource]], some facts.decisionAt⟩

def indispensableGuard (facts : Facts) : Guard :=
  .any [.fact "Die Freiheitsstrafe ist zur Einwirkung auf den Täter unerläßlich"
        facts.indispensableForInfluence [shortPrisonSource],
    .fact "Die Freiheitsstrafe ist zur Verteidigung der Rechtsordnung unerläßlich"
        facts.indispensableForDefence [shortPrisonSource]]

def shortPrisonRule (facts : Facts) : Branch Outcome :=
  ⟨"short-prison-exceptional", [shortPrisonSource], facts.actSubject, .shortPrisonExceptional,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      minMeasureGuard "Die Freiheitsstrafe liegt unter sechs Monaten"
        facts.imposedPrisonMonths underSixMonths [shortPrisonSource],
      .fact "Besondere Umstände liegen in der Tat oder der Persönlichkeit des Täters"
        facts.specialCircumstances [shortPrisonSource],
      indispensableGuard facts], some facts.decisionAt⟩

def fineInsteadRule (facts : Facts) : Branch Outcome :=
  ⟨"fine-instead-of-short-prison", [shortPrisonSource, fineInsteadSource], facts.actSubject, .fineInsteadOfShortPrison,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Das Gesetz droht keine Geldstrafe an"
        facts.noFineThreatened [fineInsteadSource],
      .fact "Eine Freiheitsstrafe von sechs Monaten oder darüber kommt nicht in Betracht"
        facts.prisonSixMonthsOrMoreNotConsidered [fineInsteadSource],
      .deny (indispensableGuard facts)], some facts.decisionAt⟩

/-- Umrechnung des § 47 Abs. 2 Satz 2: mit beiden Feststellungen als `.check`, sonst offen. -/
def fineMinimumGuard (facts : Facts) : Guard :=
  match facts.threatenedMinMonths, facts.fineMinimumDailyRates with
  | some months, some rates =>
      .check "Dreißig Tagessätze entsprechen einem Monat Freiheitsstrafe"
        (decide (rates = fineRatesForMonths months))
  | _, _ =>
      .fact "Angedrohtes Mindestmaß in Monaten und Mindestmaß der Geldstrafe in Tagessätzen sind festgestellt"
        .unknown [fineInsteadSource]

def fineMinimumRule (facts : Facts) : Branch Outcome :=
  ⟨"fine-minimum-from-increased-minimum", [shortPrisonSource, fineInsteadSource], facts.actSubject,
    .fineMinimumFromIncreasedMinimum,
    .all [observedTime "Entscheidung" facts.decisionAt facts.asOf,
      .fact "Das Gesetz droht keine Geldstrafe an"
        facts.noFineThreatened [fineInsteadSource],
      .fact "Eine Freiheitsstrafe von sechs Monaten oder darüber kommt nicht in Betracht"
        facts.prisonSixMonthsOrMoreNotConsidered [fineInsteadSource],
      .deny (indispensableGuard facts),
      .fact "Das Gesetz droht ein erhöhtes Mindestmaß der Freiheitsstrafe an"
        facts.increasedMinimumThreatened [fineInsteadSource],
      fineMinimumGuard facts], some facts.decisionAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  guiltBasisRule facts, futureLifeEffectsRule facts, weighingRule facts,
  motivesRule facts, attitudeRule facts, dutyViolationRule facts, mannerRule facts,
  priorLifeRule facts, postOffenceRule facts, tatbestandFeaturesRule facts,
  settlementMitigationRule facts, settlementWaiverPrisonRule facts, settlementWaiverFineRule facts,
  crownDetectionRule facts, crownPreventionRule facts, crownLifeReplacementRule facts,
  crownWaiverRule facts, crownFactorsRule facts, crownExclusionRule facts,
  shortPrisonRule facts, fineInsteadRule facts, fineMinimumRule facts ]

theorem numericBoundaries :
    withinOneYear 12 = true ∧ withinOneYear 13 = false ∧
    within360Rates 360 = true ∧ within360Rates 361 = false ∧
    atMostThreeYears 36 = true ∧ atMostThreeYears 37 = false ∧
    atLeastTenYears 119 = false ∧ atLeastTenYears 120 = true ∧
    underSixMonths 0 = false ∧ underSixMonths 1 = true ∧
    underSixMonths 5 = true ∧ underSixMonths 6 = false ∧
    fineRatesForMonths 1 = 30 ∧ fineRatesForMonths 3 = 90 ∧ fineRatesForMonths 6 = 180 := by
  decide

theorem participantWithoutBeyond_blocksDetection (facts : Facts)
    (part : facts.participatedInOffence = .yes)
    (beyond : facts.contributionBeyondOwn = .no) :
    (crownDetectionRule facts).supported = false := by
  simp [crownDetectionRule, crownDetectionGroundGuard, beyondOwnGuard, Branch.supported,
    Guard.all, Guard.any, Guard.deny, Guard.fact, Guard.established, part, beyond]

theorem disclosureAfterOpening_blocksMitigation (facts : Facts)
    (after : facts.disclosedOnlyAfterOpeningMainProceedings = .yes) :
    (crownDetectionRule facts).supported = false ∧
    (crownPreventionRule facts).supported = false ∧
    (crownWaiverRule facts).supported = false := by
  simp [crownDetectionRule, crownPreventionRule, crownWaiverRule, crownExclusionDenyGuard,
    Branch.supported, Guard.all, Guard.deny, Guard.fact, Guard.established, after]

theorem shortPrisonOverFive_refuted (facts : Facts)
    (months : facts.imposedPrisonMonths = some 6) :
    (shortPrisonRule facts).supported = false := by
  simp [shortPrisonRule, Branch.supported, Guard.all, Guard.established, Guard.check,
    minMeasureGuard, underSixMonths, months, observedTime]

private def base : Facts := {
  guiltDetermined := .no
  futureLifeEffectsConsidered := .no
  circumstancesForAndAgainstWeighed := .no
  motivesAndGoalsConsidered := .no
  attitudeAndWillConsidered := .no
  degreeOfDutyViolationConsidered := .no
  mannerAndConsequencesConsidered := .no
  priorLifeAndCircumstancesConsidered := .no
  postOffenceConductConsidered := .no
  circumstanceIsStatutoryFeature := .no
  settlementEffort := .no
  reparationMade := .no
  reparationSeriouslyStriven := .no
  significantPersonalPerformanceRequired := .no
  victimCompensated := .no
  verwirktPrisonMonths := none
  verwirktDailyRates := none
  qualifyingOffenceThreatened := .no
  voluntaryDisclosureAidedDetection := .no
  voluntaryTimelyDisclosurePreventing := .no
  participatedInOffence := .no
  contributionBeyondOwn := .no
  exclusivelyLifeThreatened := .no
  exclusivelyTemporaryThreatened := .no
  replacementPrisonMonths := none
  disclosureFactorsConsidered := .no
  disclosureRelationConsidered := .no
  disclosedOnlyAfterOpeningMainProceedings := .no
  imposedPrisonMonths := none
  specialCircumstances := .no
  indispensableForInfluence := .no
  indispensableForDefence := .no
  noFineThreatened := .no
  prisonSixMonthsOrMoreNotConsidered := .no
  increasedMinimumThreatened := .no
  threatenedMinMonths := none
  fineMinimumDailyRates := none }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem frameworkCases :
    (guiltBasisRule { base with guiltDetermined := .yes, futureLifeEffectsConsidered := .yes, circumstancesForAndAgainstWeighed := .yes, motivesAndGoalsConsidered := .yes, attitudeAndWillConsidered := .yes, degreeOfDutyViolationConsidered := .yes, mannerAndConsequencesConsidered := .yes, priorLifeAndCircumstancesConsidered := .yes, postOffenceConductConsidered := .yes }).supported = true ∧
    (motivesRule { base with motivesAndGoalsConsidered := .yes }).supported = true ∧
    (postOffenceRule { base with postOffenceConductConsidered := .yes }).supported = true ∧
    openBranch (dutyViolationRule { base with degreeOfDutyViolationConsidered := .unknown }) = true ∧
    (mannerRule { base with mannerAndConsequencesConsidered := .no }).supported = false ∧
    openBranch (guiltBasisRule { base with guiltDetermined := .unknown }) = true ∧
    (tatbestandFeaturesRule { base with circumstanceIsStatutoryFeature := .yes }).supported = true ∧
    (tatbestandFeaturesRule base).supported = false ∧
    (weighingRule { base with circumstancesForAndAgainstWeighed := .yes }).supported = true := by
  decide

theorem settlementCases :
    (settlementMitigationRule { base with settlementEffort := .yes, reparationMade := .yes }).supported = true ∧
    openBranch (settlementWaiverPrisonRule { base with settlementEffort := .yes, reparationMade := .yes }) = true ∧
    (settlementWaiverPrisonRule { base with settlementEffort := .yes, reparationSeriouslyStriven := .yes, verwirktPrisonMonths := some 12 }).supported = true ∧
    (settlementWaiverPrisonRule { base with settlementEffort := .yes, reparationSeriouslyStriven := .yes, verwirktPrisonMonths := some 13 }).supported = false ∧
    (settlementWaiverFineRule { base with significantPersonalPerformanceRequired := .yes, victimCompensated := .yes, verwirktDailyRates := some 360 }).supported = true ∧
    (settlementWaiverFineRule { base with significantPersonalPerformanceRequired := .yes, victimCompensated := .yes, verwirktDailyRates := some 361 }).supported = false ∧
    (settlementMitigationRule { base with settlementEffort := .yes, significantPersonalPerformanceRequired := .yes, victimCompensated := .yes }).supported = true ∧
    (settlementMitigationRule { base with settlementEffort := .yes }).supported = false := by
  decide

theorem crownCases :
    (crownDetectionRule { base with qualifyingOffenceThreatened := .yes, voluntaryDisclosureAidedDetection := .yes, participatedInOffence := .yes, contributionBeyondOwn := .yes }).supported = true ∧
    (crownDetectionRule { base with qualifyingOffenceThreatened := .yes, voluntaryDisclosureAidedDetection := .yes, participatedInOffence := .yes, contributionBeyondOwn := .no }).supported = false ∧
    (crownPreventionRule { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyLifeThreatened := .yes, replacementPrisonMonths := some 120, disclosureFactorsConsidered := .yes, disclosureRelationConsidered := .yes }).supported = true ∧
    (crownLifeReplacementRule { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyLifeThreatened := .yes, replacementPrisonMonths := some 120 }).supported = true ∧
    (crownLifeReplacementRule { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyLifeThreatened := .yes, replacementPrisonMonths := some 119 }).supported = false ∧
    (crownFactorsRule { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, disclosureFactorsConsidered := .yes, disclosureRelationConsidered := .yes }).supported = true ∧
    (crownWaiverRule { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyTemporaryThreatened := .yes, verwirktPrisonMonths := some 36 }).supported = true ∧
    (crownWaiverRule { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyTemporaryThreatened := .yes, verwirktPrisonMonths := some 37 }).supported = false ∧
    (crownExclusionRule { base with disclosedOnlyAfterOpeningMainProceedings := .yes }).supported = true := by
  decide

theorem shortPrisonCases :
    (shortPrisonRule { base with imposedPrisonMonths := some 5, specialCircumstances := .yes, indispensableForInfluence := .yes }).supported = true ∧
    (shortPrisonRule { base with imposedPrisonMonths := some 6, specialCircumstances := .yes, indispensableForInfluence := .yes }).supported = false ∧
    (shortPrisonRule { base with imposedPrisonMonths := some 3, specialCircumstances := .no, indispensableForInfluence := .yes }).supported = false ∧
    openBranch (shortPrisonRule { base with specialCircumstances := .yes, indispensableForDefence := .yes }) = true ∧
    (fineInsteadRule { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes }).supported = true ∧
    (fineInsteadRule { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes, indispensableForInfluence := .yes }).supported = false ∧
    (fineMinimumRule { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes, increasedMinimumThreatened := .yes, threatenedMinMonths := some 3, fineMinimumDailyRates := some 90 }).supported = true ∧
    (fineMinimumRule { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes, increasedMinimumThreatened := .yes, threatenedMinMonths := some 3, fineMinimumDailyRates := some 60 }).supported = false := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "sentencing"
  title := "Grundsätze der Strafzumessung, Täter-Opfer-Ausgleich, Kronzeugenregelung und kurze Freiheitsstrafe (§§ 46, 46a, 46b, 47 StGB)"
  cases := [
    exampleCase "se-guilt-weighing-full-catalogue"
      "Die Schuld ist festgestellt; die Wirkungen auf das künftige Leben, die Abwägung und sämtliche Umstände des § 46 Abs. 2 sind berücksichtigt."
      { base with guiltDetermined := .yes, futureLifeEffectsConsidered := .yes, circumstancesForAndAgainstWeighed := .yes, motivesAndGoalsConsidered := .yes, attitudeAndWillConsidered := .yes, degreeOfDutyViolationConsidered := .yes, mannerAndConsequencesConsidered := .yes, priorLifeAndCircumstancesConsidered := .yes, postOffenceConductConsidered := .yes },
    exampleCase "se-catalogue-partial-and-open"
      "Schuld und die Gruppen Beweggründe, Gesinnung und Vorleben sind festgestellt; Pflichtwidrigkeit und Nachtatverhalten sind ungeklärt, Art der Ausführung ist nicht berücksichtigt."
      { base with guiltDetermined := .yes, futureLifeEffectsConsidered := .unknown, motivesAndGoalsConsidered := .yes, attitudeAndWillConsidered := .yes, degreeOfDutyViolationConsidered := .unknown, mannerAndConsequencesConsidered := .no, priorLifeAndCircumstancesConsidered := .yes, postOffenceConductConsidered := .unknown },
    exampleCase "se-tatbestand-features-excluded"
      "Die Schuld ist festgestellt; ein berücksichtigter Umstand ist schon Merkmal des gesetzlichen Tatbestandes."
      { base with guiltDetermined := .yes, circumstanceIsStatutoryFeature := .yes },
    exampleCase "se-settlement-reparation-mitigation-open-waiver"
      "Der Täter hat sich im Bemühen um einen Ausgleich mit dem Verletzten um Ausgleich bemüht und seine Tat überwiegend wiedergutgemacht; eine verwirkte Obergrenze ist nicht festgestellt."
      { base with settlementEffort := .yes, reparationMade := .yes },
    exampleCase "se-settlement-waiver-prison-twelve-months"
      "Der Täter hat sich um Ausgleich bemüht und die Wiedergutmachung ernsthaft erstrebt; verwirkt ist eine Freiheitsstrafe von zwölf Monaten."
      { base with settlementEffort := .yes, reparationSeriouslyStriven := .yes, verwirktPrisonMonths := some 12 },
    exampleCase "se-compensation-waiver-fine-360-rates"
      "Die Wiedergutmachung erforderte erhebliche persönliche Leistungen; das Opfer ist überwiegend entschädigt und verwirkt ist eine Geldstrafe von dreihundertsechzig Tagessätzen."
      { base with significantPersonalPerformanceRequired := .yes, victimCompensated := .yes, verwirktDailyRates := some 360 },
    exampleCase "se-reparation-over-waiver-limits"
      "Ausgleichsbemühen und überwiegende Wiedergutmachung liegen vor; verwirkt sind vierundzwanzig Monate Freiheitsstrafe beziehungsweise dreihunderteinundsechzig Tagessätze."
      { base with settlementEffort := .yes, reparationMade := .yes, verwirktPrisonMonths := some 24, verwirktDailyRates := some 361 },
    exampleCase "se-crown-detection-beyond-own-contribution"
      "Der Täter einer mit erhöhtem Mindestmaß bedrohten Tat war beteiligt, hat sein Wissen freiwillig offenbart, wesentlich zur Aufdeckung beigetragen und sich über den eigenen Tatbeitrag hinaus betätigt; offenbart wurde vor der Eröffnung des Hauptverfahrens."
      { base with qualifyingOffenceThreatened := .yes, voluntaryDisclosureAidedDetection := .yes, participatedInOffence := .yes, contributionBeyondOwn := .yes },
    exampleCase "se-crown-prevention-life-ten-years"
      "Der Täter hat rechtzeitig freiwillig eine geplante Tat nach § 100a Abs. 2 StPO verhindert; ausschließlich lebenslange Freiheitsstrafe ist angedroht, einhundertzwanzig Monate treten an ihre Stelle und die Faktoren des Absatzes 2 sind berücksichtigt."
      { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyLifeThreatened := .yes, replacementPrisonMonths := some 120, disclosureFactorsConsidered := .yes, disclosureRelationConsidered := .yes },
    exampleCase "se-crown-life-under-ten-years"
      "Wie im Fall der rechtzeitigen Verhinderung mit ausschließlich angedrohter lebenslanger Freiheitsstrafe, jedoch beträgt die Ersatzfreiheitsstrafe nur einhundertneunzehn Monate."
      { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyLifeThreatened := .yes, replacementPrisonMonths := some 119 },
    exampleCase "se-crown-waiver-three-years"
      "Der Täter hat rechtzeitig freiwillig eine geplante Tat verhindert; die Straftat ist ausschließlich mit zeitiger Freiheitsstrafe bedroht und er hat sechsunddreißig Monate verwirkt."
      { base with qualifyingOffenceThreatened := .yes, voluntaryTimelyDisclosurePreventing := .yes, exclusivelyTemporaryThreatened := .yes, verwirktPrisonMonths := some 36 },
    exampleCase "se-crown-excluded-after-opening-proceedings"
      "Der beteiligte Täter hat sein Wissen wesentlich zur Aufdeckung beigetragen, jedoch erst, nachdem die Eröffnung des Hauptverfahrens gegen ihn beschlossen worden war."
      { base with qualifyingOffenceThreatened := .yes, voluntaryDisclosureAidedDetection := .yes, participatedInOffence := .yes, contributionBeyondOwn := .yes, disclosedOnlyAfterOpeningMainProceedings := .yes },
    exampleCase "se-crown-participant-without-beyond-contribution"
      "Der an der Tat beteiligte Täter hat durch freiwillige Offenbarung zur Aufdeckung beigetragen, sein Beitrag erstreckt sich jedoch nicht über den eigenen Tatbeitrag hinaus."
      { base with qualifyingOffenceThreatened := .yes, voluntaryDisclosureAidedDetection := .yes, participatedInOffence := .yes, contributionBeyondOwn := .no },
    exampleCase "se-short-prison-five-months-exceptional"
      "Eine Freiheitsstrafe von fünf Monaten ist verhängt; besondere Umstände in Tat oder Persönlichkeit machen sie zur Einwirkung auf den Täter unerläßlich."
      { base with imposedPrisonMonths := some 5, specialCircumstances := .yes, indispensableForInfluence := .yes },
    exampleCase "se-short-prison-six-months-not-short"
      "Eine Freiheitsstrafe von sechs Monaten ist verhängt; besondere Umstände und Unerläßlichkeit sind festgestellt."
      { base with imposedPrisonMonths := some 6, specialCircumstances := .yes, indispensableForInfluence := .yes },
    exampleCase "se-fine-instead-of-short-prison"
      "Das Gesetz droht keine Geldstrafe an, eine Freiheitsstrafe von sechs Monaten oder darüber kommt nicht in Betracht und eine kurze Freiheitsstrafe nach Absatz 1 ist nicht unerläßlich."
      { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes },
    exampleCase "se-fine-minimum-thirty-per-month"
      "Das Gesetz droht ein erhöhtes Mindestmaß von drei Monaten ohne Geldstrafe an; das Mindestmaß der Geldstrafe beträgt neunzig Tagessätze und eine kurze Freiheitsstrafe ist nicht unerläßlich."
      { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes, increasedMinimumThreatened := .yes, threatenedMinMonths := some 3, fineMinimumDailyRates := some 90 },
    exampleCase "se-fine-minimum-wrong-conversion"
      "Das Gesetz droht ein erhöhtes Mindestmaß von drei Monaten ohne Geldstrafe an; das Mindestmaß der Geldstrafe beträgt sechzig Tagessätze und eine kurze Freiheitsstrafe ist nicht unerläßlich."
      { base with noFineThreatened := .yes, prisonSixMonthsOrMoreNotConsidered := .yes, increasedMinimumThreatened := .yes, threatenedMinMonths := some 3, fineMinimumDailyRates := some 60 }] }

end GermanLegalLean.StGB.Sentencing
