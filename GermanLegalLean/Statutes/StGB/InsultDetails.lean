import GermanLegalLean.Statutes.StGB.Package

namespace GermanLegalLean.StGB.InsultDetails

open GermanLegalLean.BGB

/-- Aussagenkennungen der Quellenakte `stgb-insult`. -/
def insultBasicSource := "stgb.185.1.insult-basic-and-qualified-penalty"
def insultQualifiedSource := "stgb.185.1.insult-qualified-modes"
def defamationBasicSource := "stgb.186.1.defamation-basic"
def defamationQualifiedSource := "stgb.186.1.defamation-qualified-modes"
def defamationNotProvablyTrueSource := "stgb.186.1.not-provably-true"
def slanderBasicSource := "stgb.187.1.slander-basic"
def slanderQualifiedSource := "stgb.187.1.slander-qualified-modes"
def slanderBetterKnowledgeSource := "stgb.187.1.against-better-knowledge-untrue-fact"
def slanderCreditSource := "stgb.187.1.suitable-to-endanger-credit"
def politicalInsultSource := "stgb.188.1.1.political-insult"
def politicalMunicipalSource := "stgb.188.1.2.political-life-to-municipal-level"
def politicalAbs2Source := "stgb.188.2.1.political-defamation-and-slander"
def legitimateCriticalSource := "stgb.193.1.critical-judgements-on-performance"
def legitimateRightsSource := "stgb.193.1.acts-192a-for-rights-or-legitimate-interests"
def legitimateSuperiorsSource := "stgb.193.1.superiors-reprimands-subordinates"
def legitimateOfficialsSource := "stgb.193.1.official-reports-or-judgements"
def legitimateSimilarSource := "stgb.193.1.similar-cases"
def legitimateFormCircumstancesSource := "stgb.193.1.only-punishable-from-form-or-circumstances"

structure Facts where
  actSubject : String := "Tat T"
  actAt : Tick := 10
  asOf : Tick := 20
  /-- § 185, Begriffsprämisse (nicht im Wortlaut des § 185): Kundgabe der Missachtung. -/
  expressesDisrespect : Evidence := .unknown
  /-- § 185, Begriffsprämisse (nicht im Wortlaut des § 185): Kundgabe der Geringschätzung. -/
  expressesContempt : Evidence := .unknown
  actedPublicly : Evidence := .unknown
  actedInAssembly : Evidence := .unknown
  /-- Durch Verbreiten eines Inhalts (§ 11 Absatz 3); der Inhaltsbegriff ist Feststellung. -/
  disseminatesContent11Abs3 : Evidence := .unknown
  /-- Mittels einer Tätlichkeit; nur Qualifikationsmodus des § 185. -/
  byPhysicalAttack : Evidence := .unknown
  assertsFact : Evidence := .unknown
  spreadsFact : Evidence := .unknown
  factRelatesToAnother : Evidence := .unknown
  suitableToMakeContemptible : Evidence := .unknown
  suitableToDegradePublicOpinion : Evidence := .unknown
  /-- Nur § 187: geeignet, dessen Kredit zu gefährden. -/
  suitableToEndangerCredit : Evidence := .unknown
  /-- § 186: die Tatsache ist erweislich wahr (Gegenfeststellung zum Zweig). -/
  factProvablyTrue : Evidence := .unknown
  /-- § 187: unwahre Tatsache. -/
  factUntrue : Evidence := .unknown
  /-- § 187: wider besseres Wissen. -/
  againstBetterKnowledge : Evidence := .unknown
  victimStandsInPoliticalLife : Evidence := .unknown
  motiveLinkedToPublicPosition : Evidence := .unknown
  suitableToConsiderablyImpedPublicWork : Evidence := .unknown
  criticalJudgementPerformance193 : Evidence := .unknown
  act192a193 : Evidence := .unknown
  forRightsOrLegitimateInterests193 : Evidence := .unknown
  superiorsReprimand193 : Evidence := .unknown
  officialReportOrJudgement193 : Evidence := .unknown
  similarCase193 : Evidence := .unknown
  insultFromForm193 : Evidence := .unknown
  insultFromCircumstances193 : Evidence := .unknown
  deriving Repr

inductive Outcome where
  | insult185
  | insult185Qualified
  | defamation186
  | defamation186Qualified
  | slander187
  | slander187Qualified
  | politicalInsult188Abs1
  | politicalDefamation188Abs2
  | politicalSlander188Abs2
  | notPunishable193
  | punishableFromFormOrCircumstances193
  deriving Repr

def Outcome.text : Outcome → String
  | .insult185 =>
      "Beleidigung (§ 185): Freiheitsstrafe bis zu einem Jahr oder Geldstrafe, wenn eine Missachtung oder Geringschätzung bekundet wird (Begriffsprämisse)."
  | .insult185Qualified =>
      "Beleidigung öffentlich, in einer Versammlung, durch Verbreiten eines Inhalts (§ 11 Absatz 3) oder mittels einer Tätlichkeit (§ 185): Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe."
  | .defamation186 =>
      "Üble Nachrede (§ 186): Freiheitsstrafe bis zu einem Jahr oder Geldstrafe, wenn eine Tatsache über einen anderen behauptet oder verbreitet wird, die verächtlich zu machen oder in der öffentlichen Meinung herabzuwürdigen geeignet ist und nicht erweislich wahr ist."
  | .defamation186Qualified =>
      "Üble Nachrede öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts (§ 11 Absatz 3) (§ 186): Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe."
  | .slander187 =>
      "Verleumdung (§ 187): Freiheitsstrafe bis zu zwei Jahren oder Geldstrafe, wenn wider besseres Wissen eine unwahre Tatsache über einen anderen behauptet oder verbreitet wird, die verächtlich zu machen, in der öffentlichen Meinung herabzuwürdigen oder dessen Kredit zu gefährden geeignet ist."
  | .slander187Qualified =>
      "Verleumdung öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts (§ 11 Absatz 3) (§ 187): Freiheitsstrafe bis zu fünf Jahren oder Geldstrafe."
  | .politicalInsult188Abs1 =>
      "Gegen eine im politischen Leben des Volkes stehende Person öffentlich, in einer Versammlung oder durch Verbreiten eines Inhalts (§ 11 Absatz 3) aus der Stellung im öffentlichen Leben zusammenhängenden Beweggründen begangene Beleidigung, geeignet, ihr öffentliches Wirken erheblich zu erschweren (§ 188 Abs. 1): Freiheitsstrafe bis zu drei Jahren oder Geldstrafe."
  | .politicalDefamation188Abs2 =>
      "Üble Nachrede gegen eine im politischen Leben des Volkes stehende Person unter den Voraussetzungen des § 188 Abs. 1 (§ 188 Abs. 2 i.V.m. § 186): Freiheitsstrafe von drei Monaten bis zu fünf Jahren."
  | .politicalSlander188Abs2 =>
      "Verleumdung gegen eine im politischen Leben des Volkes stehende Person unter den Voraussetzungen des § 188 Abs. 1 (§ 188 Abs. 2 i.V.m. § 187): Freiheitsstrafe von sechs Monaten bis zu fünf Jahren."
  | .notPunishable193 =>
      "Katalogfall des § 193, aus dessen Form oder Begleitumständen keine Beleidigung hervorgeht: nur insofern strafbar, als eine Beleidigung aus der Form der Äußerung oder aus den Umständen hervorgeht; geht sie daraus nicht hervor, ist die Tat nach § 193 nicht strafbar."
  | .punishableFromFormOrCircumstances193 =>
      "Katalogfall des § 193, aus dessen Form der Äußerung oder den Begleitumständen eine Beleidigung hervorgeht: insoweit strafbar (§ 193)."

def insult185CoreGuard (facts : Facts) : Guard :=
  .any [.fact "Die Äußerung bekundet Missachtung"
          facts.expressesDisrespect [insultBasicSource],
        .fact "Die Äußerung bekundet Geringschätzung"
          facts.expressesContempt [insultBasicSource]]

def publicAssemblyContentGuard (facts : Facts) (source : String) : Guard :=
  .any [.fact "Die Tat wird öffentlich begangen" facts.actedPublicly [source],
        .fact "Die Tat wird in einer Versammlung begangen" facts.actedInAssembly [source],
        .fact "Die Tat wird durch Verbreiten eines Inhalts (§ 11 Absatz 3) begangen"
          facts.disseminatesContent11Abs3 [source]]

def qualified185Guard (facts : Facts) : Guard :=
  .any [.fact "Die Beleidigung wird öffentlich begangen" facts.actedPublicly [insultQualifiedSource],
        .fact "Die Beleidigung wird in einer Versammlung begangen" facts.actedInAssembly [insultQualifiedSource],
        .fact "Die Beleidigung wird durch Verbreiten eines Inhalts (§ 11 Absatz 3) begangen"
          facts.disseminatesContent11Abs3 [insultQualifiedSource],
        .fact "Die Beleidigung wird mittels einer Tätlichkeit begangen"
          facts.byPhysicalAttack [insultQualifiedSource]]

def factAssertedOrSpreadGuard (facts : Facts) (source : String) : Guard :=
  .any [.fact "Der Täter behauptet eine Tatsache" facts.assertsFact [source],
        .fact "Der Täter verbreitet eine Tatsache" facts.spreadsFact [source]]

def relatesToAnotherGuard (facts : Facts) (source : String) : Guard :=
  .fact "Die Tatsache steht in Beziehung auf einen anderen" facts.factRelatesToAnother [source]

def suitable186Guard (facts : Facts) : Guard :=
  .any [.fact "Die Tatsache ist geeignet, den anderen verächtlich zu machen"
          facts.suitableToMakeContemptible [defamationBasicSource],
        .fact "Die Tatsache ist geeignet, den anderen in der öffentlichen Meinung herabzuwürdigen"
          facts.suitableToDegradePublicOpinion [defamationBasicSource]]

def suitable187Guard (facts : Facts) : Guard :=
  .any [.fact "Die unwahre Tatsache ist geeignet, den anderen verächtlich zu machen"
          facts.suitableToMakeContemptible [slanderBasicSource],
        .fact "Die unwahre Tatsache ist geeignet, den anderen in der öffentlichen Meinung herabzuwürdigen"
          facts.suitableToDegradePublicOpinion [slanderBasicSource],
        .fact "Die unwahre Tatsache ist geeignet, dessen Kredit zu gefährden"
          facts.suitableToEndangerCredit [slanderCreditSource]]

def core186Guard (facts : Facts) : Guard :=
  .all [factAssertedOrSpreadGuard facts defamationBasicSource, relatesToAnotherGuard facts defamationBasicSource,
    suitable186Guard facts,
    .deny (.fact "Diese Tatsache ist erweislich wahr" facts.factProvablyTrue [defamationNotProvablyTrueSource])]

def core187Guard (facts : Facts) : Guard :=
  .all [factAssertedOrSpreadGuard facts slanderBasicSource, relatesToAnotherGuard facts slanderBasicSource,
    suitable187Guard facts,
    .fact "Die Tatsache ist unwahr" facts.factUntrue [slanderBetterKnowledgeSource],
    .fact "Der Täter behauptet oder verbreitet die unwahre Tatsache wider besseres Wissen"
      facts.againstBetterKnowledge [slanderBetterKnowledgeSource]]

def political188Guard (facts : Facts) : Guard :=
  .all [.fact "Die betroffene Person steht im politischen Leben des Volkes"
          facts.victimStandsInPoliticalLife [politicalInsultSource],
        .fact "Die Tat wird aus Beweggründen begangen, die mit der Stellung des Beleidigten im öffentlichen Leben zusammenhängen"
          facts.motiveLinkedToPublicPosition [politicalInsultSource],
        .fact "Die Tat ist geeignet, sein öffentliches Wirken erheblich zu erschweren"
          facts.suitableToConsiderablyImpedPublicWork [politicalInsultSource]]

def catalogue193Guard (facts : Facts) : Guard :=
  .any [.fact "Es liegt ein tadelndes Urteil über eine wissenschaftliche, künstlerische oder gewerbliche Leistung vor"
          facts.criticalJudgementPerformance193 [legitimateCriticalSource],
        .all [.fact "Es liegt eine Äußerung oder Tathandlung nach § 192a vor"
                facts.act192a193 [legitimateRightsSource],
              .fact "Sie wird zur Ausführung oder Verteidigung von Rechten oder zur Wahrnehmung berechtigter Interessen vorgenommen"
                facts.forRightsOrLegitimateInterests193 [legitimateRightsSource]],
        .fact "Es liegen Vorhaltungen oder Rügen eines Vorgesetzten gegen einen Untergebenen vor"
          facts.superiorsReprimand193 [legitimateSuperiorsSource],
        .fact "Es liegt eine dienstliche Anzeige oder ein Urteil von seiten eines Beamten vor"
          facts.officialReportOrJudgement193 [legitimateOfficialsSource],
        .fact "Es liegt ein ähnlicher Fall im Sinne des § 193 vor"
          facts.similarCase193 [legitimateSimilarSource]]

def insultFromFormOrCircumstancesGuard (facts : Facts) : Guard :=
  .any [.fact "Eine Beleidigung geht aus der Form der Äußerung hervor"
          facts.insultFromForm193 [legitimateFormCircumstancesSource],
        .fact "Eine Beleidigung geht aus den Umständen, unter welchen sie geschah, hervor"
          facts.insultFromCircumstances193 [legitimateFormCircumstancesSource]]

def insult185Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-185-insult", [insultBasicSource], facts.actSubject, .insult185,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, insult185CoreGuard facts], some facts.actAt⟩

def insult185QualifiedRule (facts : Facts) : Branch Outcome :=
  ⟨"in-185-insult-qualified", [insultBasicSource, insultQualifiedSource], facts.actSubject, .insult185Qualified,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, insult185CoreGuard facts, qualified185Guard facts], some facts.actAt⟩

def defamation186Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-186-defamation", [defamationBasicSource, defamationNotProvablyTrueSource], facts.actSubject, .defamation186,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, core186Guard facts], some facts.actAt⟩

def defamation186QualifiedRule (facts : Facts) : Branch Outcome :=
  ⟨"in-186-defamation-qualified", [defamationBasicSource, defamationNotProvablyTrueSource, defamationQualifiedSource], facts.actSubject, .defamation186Qualified,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, core186Guard facts, publicAssemblyContentGuard facts defamationQualifiedSource], some facts.actAt⟩

def slander187Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-187-slander", [slanderBasicSource, slanderBetterKnowledgeSource, slanderCreditSource], facts.actSubject, .slander187,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, core187Guard facts], some facts.actAt⟩

def slander187QualifiedRule (facts : Facts) : Branch Outcome :=
  ⟨"in-187-slander-qualified", [slanderBasicSource, slanderBetterKnowledgeSource, slanderCreditSource, slanderQualifiedSource], facts.actSubject, .slander187Qualified,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, core187Guard facts, publicAssemblyContentGuard facts slanderQualifiedSource], some facts.actAt⟩

def politicalInsult188Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-188-political-insult", [politicalInsultSource, politicalMunicipalSource, insultBasicSource], facts.actSubject, .politicalInsult188Abs1,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, insult185CoreGuard facts, political188Guard facts, publicAssemblyContentGuard facts politicalInsultSource], some facts.actAt⟩

def politicalDefamation188Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-188-political-defamation", [politicalAbs2Source, politicalInsultSource, politicalMunicipalSource, defamationBasicSource, defamationNotProvablyTrueSource], facts.actSubject, .politicalDefamation188Abs2,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, core186Guard facts, political188Guard facts, publicAssemblyContentGuard facts politicalInsultSource], some facts.actAt⟩

def politicalSlander188Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-188-political-slander", [politicalAbs2Source, politicalInsultSource, politicalMunicipalSource, slanderBasicSource, slanderBetterKnowledgeSource, slanderCreditSource], facts.actSubject, .politicalSlander188Abs2,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, core187Guard facts, political188Guard facts, publicAssemblyContentGuard facts politicalInsultSource], some facts.actAt⟩

def legitimateInterest193Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-193-legitimate-interest-not-punishable", [legitimateCriticalSource, legitimateRightsSource, legitimateSuperiorsSource, legitimateOfficialsSource, legitimateSimilarSource, legitimateFormCircumstancesSource], facts.actSubject, .notPunishable193,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, catalogue193Guard facts, .deny (insultFromFormOrCircumstancesGuard facts)], some facts.actAt⟩

def punishableFromFormOrCircumstances193Rule (facts : Facts) : Branch Outcome :=
  ⟨"in-193-punishable-from-form-or-circumstances", [legitimateCriticalSource, legitimateRightsSource, legitimateSuperiorsSource, legitimateOfficialsSource, legitimateSimilarSource, legitimateFormCircumstancesSource], facts.actSubject, .punishableFromFormOrCircumstances193,
    .all [observedTime "Begehung der Tat" facts.actAt facts.asOf, catalogue193Guard facts, insultFromFormOrCircumstancesGuard facts], some facts.actAt⟩

def branches (facts : Facts) : List (Branch Outcome) := [
  insult185Rule facts, insult185QualifiedRule facts, defamation186Rule facts, defamation186QualifiedRule facts,
  slander187Rule facts, slander187QualifiedRule facts, politicalInsult188Rule facts, politicalDefamation188Rule facts,
  politicalSlander188Rule facts, legitimateInterest193Rule facts, punishableFromFormOrCircumstances193Rule facts ]

theorem provablyTrue_blocksDefamation186 (facts : Facts)
    (provablyTrue : facts.factProvablyTrue = .yes) :
    (defamation186Rule facts).supported = false := by
  simp [defamation186Rule, core186Guard, Branch.supported, Guard.all, Guard.conj, Guard.deny, Guard.neg, Guard.fact, Guard.established, provablyTrue]

theorem insultFromForm193_blocksLegitimateInterest193 (facts : Facts)
    (fromForm : facts.insultFromForm193 = .yes) :
    (legitimateInterest193Rule facts).supported = false := by
  simp [legitimateInterest193Rule, insultFromFormOrCircumstancesGuard, Branch.supported, Guard.all, Guard.conj, Guard.deny, Guard.neg, Guard.any, Guard.disj, Guard.fact, Guard.established, fromForm]

private def base : Facts := {
  expressesDisrespect := .no
  expressesContempt := .no
  actedPublicly := .no
  actedInAssembly := .no
  disseminatesContent11Abs3 := .no
  byPhysicalAttack := .no
  assertsFact := .no
  spreadsFact := .no
  factRelatesToAnother := .no
  suitableToMakeContemptible := .no
  suitableToDegradePublicOpinion := .no
  suitableToEndangerCredit := .no
  factProvablyTrue := .no
  factUntrue := .no
  againstBetterKnowledge := .no
  victimStandsInPoliticalLife := .no
  motiveLinkedToPublicPosition := .no
  suitableToConsiderablyImpedPublicWork := .no
  criticalJudgementPerformance193 := .no
  act192a193 := .no
  forRightsOrLegitimateInterests193 := .no
  superiorsReprimand193 := .no
  officialReportOrJudgement193 := .no
  similarCase193 := .no
  insultFromForm193 := .no
  insultFromCircumstances193 := .no }

private def openBranch (branch : Branch Outcome) : Bool :=
  !branch.supported && !branch.guard.established false

theorem baseClosed :
    (insult185Rule base).supported = false ∧ openBranch (insult185Rule base) = false ∧
    (insult185QualifiedRule base).supported = false ∧ openBranch (insult185QualifiedRule base) = false ∧
    (defamation186Rule base).supported = false ∧ openBranch (defamation186Rule base) = false ∧
    (defamation186QualifiedRule base).supported = false ∧ openBranch (defamation186QualifiedRule base) = false ∧
    (slander187Rule base).supported = false ∧ openBranch (slander187Rule base) = false ∧
    (slander187QualifiedRule base).supported = false ∧ openBranch (slander187QualifiedRule base) = false ∧
    (politicalInsult188Rule base).supported = false ∧ openBranch (politicalInsult188Rule base) = false ∧
    (politicalDefamation188Rule base).supported = false ∧ openBranch (politicalDefamation188Rule base) = false ∧
    (politicalSlander188Rule base).supported = false ∧ openBranch (politicalSlander188Rule base) = false ∧
    (legitimateInterest193Rule base).supported = false ∧ openBranch (legitimateInterest193Rule base) = false ∧
    (punishableFromFormOrCircumstances193Rule base).supported = false ∧ openBranch (punishableFromFormOrCircumstances193Rule base) = false := by
  decide

theorem insultCases :
    (insult185Rule { base with expressesDisrespect := .yes }).supported = true ∧
    (insult185Rule { base with expressesContempt := .yes }).supported = true ∧
    (insult185Rule { base with expressesDisrespect := .no, expressesContempt := .no }).supported = false ∧
    openBranch (insult185Rule { base with expressesDisrespect := .unknown }) = true ∧
    (insult185QualifiedRule { base with expressesDisrespect := .yes, actedPublicly := .yes }).supported = true ∧
    (insult185QualifiedRule { base with expressesDisrespect := .yes, byPhysicalAttack := .yes }).supported = true ∧
    (insult185QualifiedRule { base with expressesDisrespect := .yes }).supported = false ∧
    (insult185QualifiedRule { base with expressesDisrespect := .yes, byPhysicalAttack := .yes, assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes }).supported = true ∧
    (defamation186QualifiedRule { base with expressesDisrespect := .yes, byPhysicalAttack := .yes, assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes }).supported = false := by
  decide

theorem defamationAndSlanderCases :
    (defamation186Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes }).supported = true ∧
    (defamation186Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factProvablyTrue := .yes }).supported = false ∧
    (defamation186Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factProvablyTrue := .unknown }).supported = false ∧
    openBranch (defamation186Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factProvablyTrue := .unknown }) = true ∧
    (defamation186QualifiedRule { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToMakeContemptible := .yes, disseminatesContent11Abs3 := .yes }).supported = true ∧
    (defamation186QualifiedRule { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToMakeContemptible := .yes, byPhysicalAttack := .yes }).supported = false ∧
    (slander187Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToEndangerCredit := .yes, factUntrue := .yes, againstBetterKnowledge := .yes }).supported = true ∧
    (slander187Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToEndangerCredit := .yes, factUntrue := .yes }).supported = false ∧
    (slander187Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToEndangerCredit := .yes, againstBetterKnowledge := .yes }).supported = false ∧
    (defamation186Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToEndangerCredit := .yes, factUntrue := .yes, againstBetterKnowledge := .yes }).supported = false ∧
    (slander187QualifiedRule { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factUntrue := .yes, againstBetterKnowledge := .yes, actedInAssembly := .yes }).supported = true := by
  decide

theorem politicalAndLegitimateInterestCases :
    (politicalInsult188Rule { base with expressesDisrespect := .yes, actedPublicly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes }).supported = true ∧
    (politicalInsult188Rule { base with expressesDisrespect := .yes, actedPublicly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes }).supported = false ∧
    openBranch (politicalInsult188Rule { base with expressesDisrespect := .yes, actedPublicly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .unknown }) = true ∧
    (politicalInsult188Rule { base with expressesDisrespect := .yes, byPhysicalAttack := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes }).supported = false ∧
    (politicalDefamation188Rule { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, disseminatesContent11Abs3 := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes }).supported = true ∧
    (politicalSlander188Rule { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToMakeContemptible := .yes, factUntrue := .yes, againstBetterKnowledge := .yes, actedInAssembly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes }).supported = true ∧
    (legitimateInterest193Rule { base with criticalJudgementPerformance193 := .yes }).supported = true ∧
    (legitimateInterest193Rule { base with criticalJudgementPerformance193 := .yes, insultFromForm193 := .yes }).supported = false ∧
    (punishableFromFormOrCircumstances193Rule { base with criticalJudgementPerformance193 := .yes, insultFromForm193 := .yes }).supported = true ∧
    (punishableFromFormOrCircumstances193Rule { base with criticalJudgementPerformance193 := .yes, insultFromCircumstances193 := .yes }).supported = true ∧
    (legitimateInterest193Rule { base with superiorsReprimand193 := .yes }).supported = true ∧
    (legitimateInterest193Rule { base with act192a193 := .yes, forRightsOrLegitimateInterests193 := .yes }).supported = true ∧
    (legitimateInterest193Rule { base with act192a193 := .yes }).supported = false ∧
    (legitimateInterest193Rule { base with officialReportOrJudgement193 := .yes }).supported = true ∧
    (legitimateInterest193Rule { base with similarCase193 := .yes }).supported = true ∧
    openBranch (legitimateInterest193Rule { base with criticalJudgementPerformance193 := .yes, insultFromForm193 := .unknown }) = true := by
  decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  { id, description, findings := (branches facts).map (Branch.map Outcome.text), asOf := some facts.asOf }

def package : Package := {
  id := "insult-details"
  title := "Beleidigung, üble Nachrede, Verleumdung, politische Personen und berechtigte Interessen (§§ 185–188, 193 StGB)"
  cases := [
    exampleCase "in-insult-basic" "Die Äußerung bekundet Missachtung; ein öffentlicher, versammlungsbezogener, inhaltsverbreitender oder tätlicher Modus ist nicht festgestellt." { base with expressesDisrespect := .yes },
    exampleCase "in-insult-contempt" "Die Äußerung bekundet Geringschätzung; ein Qualifikationsmodus ist nicht festgestellt." { base with expressesContempt := .yes },
    exampleCase "in-insult-basis-open" "Ob die Äußerung Missachtung bekundet, ist ungeklärt; Geringschätzung ist ausdrücklich nicht festgestellt." { base with expressesDisrespect := .unknown },
    exampleCase "in-insult-qualified-public" "Die Geringschätzung bekundende Beleidigung wird öffentlich begangen." { base with expressesContempt := .yes, actedPublicly := .yes },
    exampleCase "in-insult-qualified-physical-attack" "Die Missachtung bekundende Beleidigung wird mittels einer Tätlichkeit begangen; eine Tatsachenbehauptung ist nicht festgestellt." { base with expressesDisrespect := .yes, byPhysicalAttack := .yes },
    exampleCase "in-defamation-basic" "Eine Tatsache über einen anderen wird behauptet; sie ist geeignet, ihn in der öffentlichen Meinung herabzuwürdigen, und erweislich wahr ist sie nicht festgestellt." { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes },
    exampleCase "in-defamation-provably-true" "Eine herabwürdigungsgeeignete Tatsache über einen anderen wird behauptet, ist aber erweislich wahr." { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factProvablyTrue := .yes },
    exampleCase "in-defamation-truth-open" "Eine herabwürdigungsgeeignete Tatsache über einen anderen wird behauptet; ob sie erweislich wahr ist, ist ungeklärt." { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factProvablyTrue := .unknown },
    exampleCase "in-defamation-qualified-content" "Eine verächtlichmachungsgeeignete Tatsache über einen anderen wird durch Verbreiten eines Inhalts (§ 11 Absatz 3) verbreitet; erweisliche Wahrheit ist nicht festgestellt." { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToMakeContemptible := .yes, disseminatesContent11Abs3 := .yes },
    exampleCase "in-defamation-physical-attack-not-qualified" "Eine herabwürdigungsgeeignete Tatsache wird behauptet und zugleich eine Tätlichkeit festgestellt; ein öffentlicher, versammlungsbezogener oder inhaltsverbreitender Modus der Tatsachenbehauptung ist nicht festgestellt." { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, byPhysicalAttack := .yes },
    exampleCase "in-slander-credit-basic" "Wider besseres Wissen wird eine unwahre Tatsache über einen anderen verbreitet, die geeignet ist, dessen Kredit zu gefährden; Verächtlichmachung oder Herabwürdigung sind nicht festgestellt." { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToEndangerCredit := .yes, factUntrue := .yes, againstBetterKnowledge := .yes },
    exampleCase "in-slander-without-better-knowledge" "Eine kreditgefährdungsgeeignete unwahre Tatsache wird verbreitet; Handeln wider besseres Wissen ist nicht festgestellt." { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToEndangerCredit := .yes, factUntrue := .yes },
    exampleCase "in-slander-qualified-assembly" "Wider besseres Wissen wird eine herabwürdigungsgeeignete unwahre Tatsache über einen anderen in einer Versammlung verbreitet." { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, factUntrue := .yes, againstBetterKnowledge := .yes, actedInAssembly := .yes },
    exampleCase "in-political-insult" "Öffentlich wird eine Missachtung bekundende Beleidigung gegen eine im politischen Leben stehende Person aus mit ihrer öffentlichen Stellung zusammenhängenden Beweggründen begangen; sie ist geeignet, ihr öffentliches Wirken erheblich zu erschweren." { base with expressesDisrespect := .yes, actedPublicly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes },
    exampleCase "in-political-insult-not-impeding" "Öffentliche Beleidigung gegen eine im politischen Leben stehende Person aus stellungsbezogenen Beweggründen; eine Eignung zur erheblichen Erschwerung ihres öffentlichen Wirkens ist nicht festgestellt." { base with expressesDisrespect := .yes, actedPublicly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes },
    exampleCase "in-political-insult-impeding-open" "Öffentliche Beleidigung gegen eine im politischen Leben stehende Person aus stellungsbezogenen Beweggründen; ob sie geeignet ist, ihr öffentliches Wirken erheblich zu erschweren, ist ungeklärt." { base with expressesDisrespect := .yes, actedPublicly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .unknown },
    exampleCase "in-political-defamation" "Durch Verbreiten eines Inhalts wird eine herabwürdigungsgeeignete, nicht erweislich wahre Tatsache über eine im politischen Leben stehende Person verbreitet; stellungsbezogene Beweggründe und Eignung zur erheblichen Erschwerung ihres öffentlichen Wirkens sind festgestellt." { base with spreadsFact := .yes, factRelatesToAnother := .yes, suitableToDegradePublicOpinion := .yes, disseminatesContent11Abs3 := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes },
    exampleCase "in-political-slander" "In einer Versammlung wird wider besseres Wissen eine verächtlichmachungsgeeignete unwahre Tatsache über eine im politischen Leben stehende Person verbreitet; stellungsbezogene Beweggründe und Eignung zur erheblichen Erschwerung ihres öffentlichen Wirkens sind festgestellt." { base with assertsFact := .yes, factRelatesToAnother := .yes, suitableToMakeContemptible := .yes, factUntrue := .yes, againstBetterKnowledge := .yes, actedInAssembly := .yes, victimStandsInPoliticalLife := .yes, motiveLinkedToPublicPosition := .yes, suitableToConsiderablyImpedPublicWork := .yes },
    exampleCase "in-legitimate-interest-critical-judgement" "Ein tadelndes Urteil über eine wissenschaftliche Leistung liegt vor; eine Beleidigung geht weder aus der Form noch aus den Umständen hervor." { base with criticalJudgementPerformance193 := .yes },
    exampleCase "in-legitimate-interest-form-insult" "Ein tadelndes Urteil über eine wissenschaftliche Leistung liegt vor, aber eine Beleidigung geht aus der Form der Äußerung hervor." { base with criticalJudgementPerformance193 := .yes, insultFromForm193 := .yes },
    exampleCase "in-legitimate-interest-superior-reprimand" "Ein Vorgesetzter rügt einen Untergebenen; eine Beleidigung geht weder aus der Form noch aus den Umständen hervor." { base with superiorsReprimand193 := .yes },
    exampleCase "in-legitimate-interest-192a-for-rights" "Eine Äußerung nach § 192a wird zur Verteidigung von Rechten vorgenommen; eine Beleidigung geht weder aus der Form noch aus den Umständen hervor." { base with act192a193 := .yes, forRightsOrLegitimateInterests193 := .yes },
    exampleCase "in-legitimate-interest-official-report" "Eine dienstliche Anzeige eines Beamten liegt vor; eine Beleidigung geht weder aus der Form noch aus den Umständen hervor." { base with officialReportOrJudgement193 := .yes },
    exampleCase "in-legitimate-interest-similar-case" "Ein ähnlicher Fall im Sinne des § 193 liegt vor; eine Beleidigung geht weder aus der Form noch aus den Umständen hervor." { base with similarCase193 := .yes },
    exampleCase "in-legitimate-interest-form-open" "Ein tadelndes Urteil über eine wissenschaftliche Leistung liegt vor; ob eine Beleidigung aus der Form hervorgeht, ist ungeklärt, und aus den Umständen geht sie nicht hervor." { base with criticalJudgementPerformance193 := .yes, insultFromForm193 := .unknown }] }

end GermanLegalLean.StGB.InsultDetails
