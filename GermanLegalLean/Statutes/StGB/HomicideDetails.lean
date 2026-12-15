import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.HomicideDetails

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-homicide`. -/
def lifeSentenceSource := "stgb.211.1.life-imprisonment-for-murder"
def killsPersonSource := "stgb.211.2.kills-a-person"
def murderLustSource := "stgb.211.2.1.murder-lust"
def sexualGratificationSource := "stgb.211.2.2.sexual-gratification"
def greedSource := "stgb.211.2.3.greed"
def lowMotivesSource := "stgb.211.2.4.low-motives"
def insidiousSource := "stgb.211.2.5.insidious"
def cruelSource := "stgb.211.2.6.cruel"
def commonDangerousMeansSource := "stgb.211.2.7.common-dangerous-means"
def enableOrConcealSource := "stgb.211.2.8.enable-or-conceal-offence"
def manslaughterSource := "stgb.212.1.manslaughter-basic"
def especiallySeriousSource := "stgb.212.2.especially-serious-life-imprisonment"
def provokedOnTheSpotSource := "stgb.213.1.provoked-on-the-spot"
def otherLessSeriousSource := "stgb.213.2.other-less-serious-case"

structure Facts where
  actSubject : String := "Tötung T"
  actAt : Tick := 10
  asOf : Tick := 20
  killsAnother : Evidence := .unknown
  murderLust : Evidence := .unknown
  sexualGratification : Evidence := .unknown
  greed : Evidence := .unknown
  lowMotives : Evidence := .unknown
  insidious : Evidence := .unknown
  cruel : Evidence := .unknown
  commonDangerousMeans : Evidence := .unknown
  enableOrConcealIntent : Evidence := .unknown
  provokedOnTheSpot : Evidence := .unknown
  otherLessSeriousCase : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | murder
  | manslaughter
  | manslaughterLessSerious
  deriving Repr

def Outcome.text : Outcome → String
  | .murder =>
      "Mord (§ 211 Abs. 1 und 2): Wer aus Mordlust, zur Befriedigung des Geschlechtstriebs, aus Habgier oder sonst aus niedrigen Beweggründen, heimtückisch oder grausam oder mit gemeingefährlichen Mitteln oder um eine andere Straftat zu ermöglichen oder zu verdecken, einen Menschen tötet, wird mit lebenslanger Freiheitsstrafe bestraft."
  | .manslaughter =>
      "Totschlag (§ 212 Abs. 1): Wer einen Menschen tötet, ohne Mörder zu sein, wird als Totschläger mit Freiheitsstrafe nicht unter fünf Jahren bestraft; ein besonders schwerer Fall (§ 212 Abs. 2) wird in diesem Zweig nicht gesondert ausgewiesen."
  | .manslaughterLessSerious =>
      "Minder schwerer Fall des Totschlags (§ 213): Die Strafe ist Freiheitsstrafe von einem Jahr bis zu zehn Jahren."

def killsGuard (facts : Facts) (source : String) : Guard :=
  .fact "Eine Person tötet einen anderen Menschen" facts.killsAnother [source]

/-- Beweggrund-Gruppe des § 211 Abs. 2: Mordlust, Geschlechtstrieb, Habgier oder
    sonstige niedrige Beweggründe sind je eigene Feststellungen in einer `.any`-Gruppe. -/
def motiveGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die Tötung geschieht aus Mordlust" facts.murderLust [murderLustSource],
    .fact "Die Tötung geschieht zur Befriedigung des Geschlechtstriebs"
      facts.sexualGratification [sexualGratificationSource],
    .fact "Die Tötung geschieht aus Habgier" facts.greed [greedSource],
    .fact "Die Tötung geschieht sonst aus niedrigen Beweggründen"
      facts.lowMotives [lowMotivesSource] ]

/-- Ausführungs-Gruppe des § 211 Abs. 2: heimtückisch, grausam oder mit
    gemeingefährlichen Mitteln. -/
def executionGuard (facts : Facts) : Guard :=
  .any [
    .fact "Die Tötung geschieht heimtückisch" facts.insidious [insidiousSource],
    .fact "Die Tötung geschieht grausam" facts.cruel [cruelSource],
    .fact "Die Tötung geschieht mit gemeingefährlichen Mitteln"
      facts.commonDangerousMeans [commonDangerousMeansSource] ]

def purposeGuard (facts : Facts) : Guard :=
  .fact "Die Tötung geschieht, um eine andere Straftat zu ermöglichen oder zu verdecken"
    facts.enableOrConcealIntent [enableOrConcealSource]

/-- Beliebiges Mordmerkmal: eines der Gruppen-Ergebnisse genügt. -/
def murderFeatureGuard (facts : Facts) : Guard :=
  .any [motiveGuard facts, executionGuard facts, purposeGuard facts]

/-- Die beiden Alternativen des § 213: Provokation auf der Stelle oder sonstiger
    minder schwerer Fall. -/
def lessSeriousGroundGuard (facts : Facts) : Guard :=
  .any [
    .fact "Der Totschläger wurde ohne eigene Schuld durch eine ihm oder einem Angehörigen zugefügte Mißhandlung oder schwere Beleidigung von dem getöteten Menschen zum Zorn gereizt und hierdurch auf der Stelle zur Tat hingerissen"
      facts.provokedOnTheSpot [provokedOnTheSpotSource],
    .fact "Sonst liegt ein minder schwerer Fall vor"
      facts.otherLessSeriousCase [otherLessSeriousSource] ]

def merkmalSources : List String := [
  murderLustSource, sexualGratificationSource, greedSource, lowMotivesSource,
  insidiousSource, cruelSource, commonDangerousMeansSource, enableOrConcealSource]

def murderRule (facts : Facts) : Branch Outcome :=
  ⟨"murder", [lifeSentenceSource, killsPersonSource] ++ merkmalSources, facts.actSubject,
    .murder,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      killsGuard facts killsPersonSource, murderFeatureGuard facts], some facts.actAt⟩

def manslaughterRule (facts : Facts) : Branch Outcome :=
  ⟨"manslaughter", [manslaughterSource, especiallySeriousSource] ++ merkmalSources,
    facts.actSubject, .manslaughter,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      killsGuard facts manslaughterSource,
      .deny (murderFeatureGuard facts)], some facts.actAt⟩

def lessSeriousRule (facts : Facts) : Branch Outcome :=
  ⟨"manslaughter-less-serious",
    [manslaughterSource] ++ merkmalSources ++ [provokedOnTheSpotSource, otherLessSeriousSource],
    facts.actSubject, .manslaughterLessSerious,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf,
      killsGuard facts manslaughterSource,
      .deny (murderFeatureGuard facts), lessSeriousGroundGuard facts], some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  murderRule facts, manslaughterRule facts, lessSeriousRule facts ]

private def base : Facts := {
  killsAnother := .yes
  murderLust := .no
  sexualGratification := .no
  greed := .no
  lowMotives := .no
  insidious := .no
  cruel := .no
  commonDangerousMeans := .no
  enableOrConcealIntent := .no
  provokedOnTheSpot := .no
  otherLessSeriousCase := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem murderCases :
    (murderRule { base with murderLust := .yes }).supported = true ∧
    (murderRule { base with sexualGratification := .yes }).supported = true ∧
    (murderRule { base with greed := .yes }).supported = true ∧
    (murderRule { base with lowMotives := .yes }).supported = true ∧
    (murderRule { base with insidious := .yes }).supported = true ∧
    (murderRule { base with cruel := .yes }).supported = true ∧
    (murderRule { base with commonDangerousMeans := .yes }).supported = true ∧
    (murderRule { base with enableOrConcealIntent := .yes }).supported = true ∧
    (manslaughterRule { base with insidious := .yes }).supported = false ∧
    (manslaughterRule { base with greed := .yes }).supported = false ∧
    (murderRule base).supported = false := by
  decide

theorem manslaughterCases :
    (manslaughterRule base).supported = true ∧
    (lessSeriousRule base).supported = false ∧
    (manslaughterRule { base with killsAnother := .no }).supported = false ∧
    openBranch (manslaughterRule { base with greed := .unknown }) = true ∧
    openBranch (murderRule { base with greed := .unknown }) = true ∧
    (manslaughterRule { base with insidious := .yes, provokedOnTheSpot := .yes }).supported = false ∧
    (lessSeriousRule { base with insidious := .yes, provokedOnTheSpot := .yes }).supported = false := by
  decide

theorem lessSeriousCases :
    (lessSeriousRule { base with provokedOnTheSpot := .yes }).supported = true ∧
    (lessSeriousRule { base with otherLessSeriousCase := .yes }).supported = true ∧
    (manslaughterRule { base with provokedOnTheSpot := .yes }).supported = true ∧
    openBranch (lessSeriousRule { base with provokedOnTheSpot := .unknown }) = true ∧
    (lessSeriousRule { base with provokedOnTheSpot := .disputed }).supported = false := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "homicide-details"
  title := "Mord, Totschlag und minder schwerer Fall des Totschlags (§§ 211–213 StGB)"
  cases := [
    exampleCase "ho-murder-lust"
      "Eine Person tötet einen anderen aus Mordlust; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with murderLust := .yes },
    exampleCase "ho-sexual-gratification"
      "Eine Person tötet einen anderen zur Befriedigung des Geschlechtstriebs; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with sexualGratification := .yes },
    exampleCase "ho-greed"
      "Eine Person tötet einen anderen aus Habgier; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with greed := .yes },
    exampleCase "ho-low-motives"
      "Eine Person tötet einen anderen sonst aus niedrigen Beweggründen; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with lowMotives := .yes },
    exampleCase "ho-insidious"
      "Eine Person tötet einen anderen heimtückisch; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with insidious := .yes },
    exampleCase "ho-cruel"
      "Eine Person tötet einen anderen grausam; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with cruel := .yes },
    exampleCase "ho-common-dangerous-means"
      "Eine Person tötet einen anderen mit gemeingefährlichen Mitteln; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with commonDangerousMeans := .yes },
    exampleCase "ho-enable-or-conceal"
      "Eine Person tötet einen anderen, um eine andere Straftat zu ermöglichen oder zu verdecken; die übrigen Mordmerkmale und ein minder schwerer Fall liegen nicht vor."
      { base with enableOrConcealIntent := .yes },
    exampleCase "ho-plain-manslaughter"
      "Eine Person tötet einen anderen; kein Mordmerkmal und kein minder schwerer Fall liegt vor."
      base,
    exampleCase "ho-less-serious-provocation"
      "Eine Person tötet einen anderen ohne Mordmerkmal; sie war ohne eigene Schuld durch Mißhandlung oder schwere Beleidigung zum Zorn gereizt und auf der Stelle zur Tat hingerissen."
      { base with provokedOnTheSpot := .yes },
    exampleCase "ho-less-serious-other"
      "Eine Person tötet einen anderen ohne Mordmerkmal; sonst liegt ein minder schwerer Fall vor."
      { base with otherLessSeriousCase := .yes },
    exampleCase "ho-feature-open"
      "Eine Person tötet einen anderen; Habgier ist ungeklärt, alle übrigen Mordmerkmale liegen nicht vor, ein minder schwerer Fall liegt nicht vor."
      { base with greed := .unknown },
    exampleCase "ho-no-killing"
      "Eine Person tötet keinen anderen Menschen; Mordmerkmale und minder schwerer Fall liegen nicht vor."
      { base with killsAnother := .no },
    exampleCase "ho-killing-open"
      "Ob eine Person einen anderen Menschen getötet hat, ist ungeklärt; Mordmerkmale und minder schwerer Fall liegen nicht vor."
      { base with killsAnother := .unknown },
    exampleCase "ho-less-serious-open"
      "Eine Person tötet einen anderen ohne Mordmerkmal; die Provokation auf der Stelle ist ungeklärt, ein sonstiger minder schwerer Fall liegt nicht vor."
      { base with provokedOnTheSpot := .unknown },
    exampleCase "ho-murder-not-less-serious"
      "Eine Person tötet einen anderen heimtückisch und war zuvor auf der Stelle zur Tat hingerissen worden."
      { base with insidious := .yes, provokedOnTheSpot := .yes }] }

end GermanLegalLean.StGB.HomicideDetails
