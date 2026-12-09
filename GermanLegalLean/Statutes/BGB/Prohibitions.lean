import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.Prohibitions

private def statuteId := "bgb.134.1.statutory-prohibition-nullity"
private def relativeId := "bgb.135.1.1.relative-alienation-prohibition"
private def executionId := "bgb.135.1.2.execution-and-arrest"
private def acquisitionId := "bgb.135.2.1.derivative-acquisition-protection"
private def authorityId := "bgb.136.1.authoritative-prohibition"
private def powerId := "bgb.137.1.disposition-power"
private def obligationId := "bgb.137.2.undertaking-to-refrain"
private def moralsId := "bgb.138.1.1.good-morals-nullity"
private def usuryId := "bgb.138.2.1.exploitative-disproportion"

private def fact (source label : String) (evidence : Evidence) : Guard :=
  .fact label evidence [source]

structure StatutoryFacts where
  transaction : Evidence := .unknown
  statutoryProhibitionApplies : Evidence := .unknown
  violation : Evidence := .unknown
  legislationProvidesDifferentConsequence : Evidence := .unknown
  deriving Repr

def statutoryViolation (f : StatutoryFacts) : Guard :=
  .all [fact statuteId "Ein Rechtsgeschäft ist vorgenommen worden" f.transaction,
    fact statuteId "Ein gesetzliches Verbot gilt für dieses Rechtsgeschäft" f.statutoryProhibitionApplies,
    fact statuteId "Das Geschäft verstößt gegen dieses Verbot" f.violation]

def statutoryNullity (f : StatutoryFacts) : Guard :=
  .all [statutoryViolation f, .deny (fact statuteId "Das Gesetz ordnet für diesen Verstoß eine andere Folge an"
    f.legislationProvidesDifferentConsequence)]

inductive DispositionMode where
  | legalTransaction | enforcement | arrestExecution | insolvencyProcedure | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Issuer where
  | court | authority | other | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure AuthoritativeFacts where
  issuer : Issuer := .unknown
  issuedAlienationProhibition : Evidence := .unknown
  withinCompetence : Evidence := .unknown
  deriving Repr

structure AcquisitionFacts where
  derivesFromNonEntitled : Evidence := .unknown
  correspondingProtectionApplies : Evidence := .unknown
  deriving Repr

structure DispositionFacts where
  mode : DispositionMode := .unknown
  disposedOfObject : Evidence := .unknown
  statutoryAlienationProhibition : Evidence := .unknown
  statutoryPurposeOnlySpecifiedPersons : Evidence := .unknown
  authoritativeProhibition : AuthoritativeFacts := {}
  violatesProhibition : Evidence := .unknown
  focusWithinProtectedClass : Evidence := .unknown
  acquisition : AcquisitionFacts := {}
  deriving Repr

def authorityEquivalence (f : AuthoritativeFacts) : Guard :=
  let competentIssuer := match f.issuer with
    | .court | .authority => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [fact authorityId "Erlass durch ein Gericht oder eine andere Behörde" competentIssuer,
    fact authorityId "Diese Stelle hat das konkrete Veräußerungsverbot erlassen" f.issuedAlienationProhibition,
    fact authorityId "Der Erlass liegt innerhalb der Zuständigkeit dieser Stelle" f.withinCompetence]

def dispositionModeCovered (mode : DispositionMode) : Guard :=
  match mode with
  | .legalTransaction => fact relativeId "Rechtsgeschäftliche Verfügung" .yes
  | .enforcement => fact executionId "Verfügung auf dem Weg der Zwangsvollstreckung" .yes
  | .arrestExecution => fact executionId "Verfügung auf dem Weg der Arrestvollziehung" .yes
  | .insolvencyProcedure =>
    fact relativeId "Die insolvenzrechtliche Behandlung und die Verfügungsart sind gesondert festzustellen" .unknown
  | .unknown => fact relativeId "Art der Verfügung ist festgestellt" .unknown
  | .disputed => fact relativeId "Art der Verfügung ist festgestellt" .disputed

private def modeMatches (label : String) (actual expected : DispositionMode) : Guard :=
  let evidence := match actual with
    | .unknown | .insolvencyProcedure => .unknown
    | .disputed => .disputed
    | _ => if actual == expected then .yes else .no
  fact executionId label evidence

def relativeProhibition (f : DispositionFacts) : Guard :=
  .any [.all [fact relativeId "Ein gesetzliches Veräußerungsverbot gilt für diesen Gegenstand"
      f.statutoryAlienationProhibition,
    fact relativeId "Das gesetzliche Verbot schützt allein bestimmte Personen"
      f.statutoryPurposeOnlySpecifiedPersons], authorityEquivalence f.authoritativeProhibition]

def relativeViolation (f : DispositionFacts) : Guard :=
  .all [fact relativeId "Über einen bestimmten Gegenstand wurde verfügt" f.disposedOfObject,
    dispositionModeCovered f.mode, relativeProhibition f,
    fact relativeId "Diese Verfügung verstößt gegen das einschlägige Verbot" f.violatesProhibition]

def inProtectedClass (f : DispositionFacts) : Guard :=
  fact relativeId "Die Person gehört zum Schutzkreis des konkreten Verbots" f.focusWithinProtectedClass

def derivativeProtection (f : AcquisitionFacts) : Guard :=
  .all [fact acquisitionId "Das Recht wird von einem hinsichtlich der Verfügung Nichtberechtigten hergeleitet"
      f.derivesFromNonEntitled,
    fact acquisitionId "Die Voraussetzungen der konkret entsprechend anwendbaren Schutzvorschrift sind erfüllt"
      f.correspondingProtectionApplies]

def relativeIneffectiveness (f : DispositionFacts) : Guard :=
  .all [relativeViolation f, inProtectedClass f, .deny (derivativeProtection f.acquisition)]

def outsideProtectedScope (f : DispositionFacts) : Guard :=
  .all [relativeViolation f, .deny (inProtectedClass f)]

def protectedDerivativeAcquisition (f : DispositionFacts) : Guard :=
  .all [relativeViolation f, inProtectedClass f, derivativeProtection f.acquisition]

structure AgreementFacts where
  rightAlienable : Evidence := .unknown
  wouldExcludePowerByTransaction : Evidence := .unknown
  wouldRestrictPowerByTransaction : Evidence := .unknown
  undertakingNotToDispose : Evidence := .unknown
  deriving Repr

def exclusionCannotAffectPower (f : AgreementFacts) : Guard :=
  .all [fact powerId "Das betroffene Recht ist veräußerlich" f.rightAlienable,
    fact powerId "Ein Rechtsgeschäft soll die Verfügungsbefugnis ausschließen" f.wouldExcludePowerByTransaction]

def restrictionCannotAffectPower (f : AgreementFacts) : Guard :=
  .all [fact powerId "Das betroffene Recht ist veräußerlich" f.rightAlienable,
    fact powerId "Ein Rechtsgeschäft soll die Verfügungsbefugnis beschränken" f.wouldRestrictPowerByTransaction]

def obligationUnaffected (f : AgreementFacts) : Guard :=
  .all [fact obligationId "Das betroffene Recht ist veräußerlich" f.rightAlienable,
    fact obligationId "Eine Verpflichtung, über das Recht nicht zu verfügen, ist für die Prüfung bezeichnet"
      f.undertakingNotToDispose]

structure Exploitation where
  vulnerability : Evidence := .unknown
  exploitedThisVulnerability : Evidence := .unknown
  deriving Repr

def Exploitation.established (x : Exploitation) (reason : String) : Guard :=
  .all [fact usuryId ("Beim anderen Teil festgestelltes Merkmal – " ++ reason) x.vulnerability,
    fact usuryId ("Gerade dieses Merkmal wird ausgebeutet – " ++ reason) x.exploitedThisVulnerability]

inductive BenefitAction where
  | promised | granted | unknown | disputed
  deriving BEq, DecidableEq, Repr

inductive Beneficiary where
  | exploitingParty | thirdParty | unknown | disputed
  deriving BEq, DecidableEq, Repr

structure UsuryFacts where
  transaction : Evidence := .unknown
  predicament : Exploitation := {}
  inexperience : Exploitation := {}
  deficientJudgment : Exploitation := {}
  significantlyWeakWill : Exploitation := {}
  benefitAction : BenefitAction := .unknown
  beneficiary : Beneficiary := .unknown
  letBenefitBePromisedOrGranted : Evidence := .unknown
  patrimonialAdvantage : Evidence := .unknown
  advantageForPerformance : Evidence := .unknown
  strikingDisproportion : Evidence := .unknown
  deriving Repr

def exploitation (f : UsuryFacts) : Guard :=
  .any [f.predicament.established "Zwangslage",
    f.inexperience.established "Unerfahrenheit",
    f.deficientJudgment.established "Mangel an Urteilsvermögen",
    f.significantlyWeakWill.established "erhebliche Willensschwäche"]

def advantageArrangement (f : UsuryFacts) : Guard :=
  let act := match f.benefitAction with
    | .promised => fact usuryId "Der konkrete Vermögensvorteil wurde versprochen" .yes
    | .granted => fact usuryId "Der konkrete Vermögensvorteil wurde gewährt" .yes
    | .unknown => fact usuryId "Ein Versprechen oder Gewähren wurde festgestellt" .unknown
    | .disputed => fact usuryId "Ein Versprechen oder Gewähren wurde festgestellt" .disputed
  let attribution := match f.beneficiary with
    | .exploitingParty => fact usuryId "Der Vorteil ist für den ausbeutenden Teil bestimmt" .yes
    | .thirdParty => fact usuryId "Der Vorteil ist für einen Dritten bestimmt" .yes
    | .unknown => fact usuryId "Der Vorteil ist für den ausbeutenden Teil oder einen Dritten bestimmt" .unknown
    | .disputed => fact usuryId "Der Vorteil ist für den ausbeutenden Teil oder einen Dritten bestimmt" .disputed
  .all [act, attribution,
    fact usuryId "Der ausbeutende Teil lässt sich oder dem Dritten diesen Vorteil versprechen oder gewähren"
      f.letBenefitBePromisedOrGranted,
    fact usuryId "Der konkrete Vorteil ist ein Vermögensvorteil" f.patrimonialAdvantage,
    fact usuryId "Der Vorteil wird gerade für die bezeichnete Leistung erlangt" f.advantageForPerformance,
    fact usuryId "Der konkrete Vorteil steht zur Leistung in einem auffälligen Missverhältnis"
      f.strikingDisproportion]

def usuryNullity (f : UsuryFacts) : Guard :=
  .all [fact usuryId "Ein Rechtsgeschäft ist vorgenommen worden" f.transaction,
    exploitation f, advantageArrangement f]

def immoralNullity (transaction moralityViolation : Evidence) : Guard :=
  .all [fact moralsId "Ein Rechtsgeschäft ist vorgenommen worden" transaction,
    fact moralsId "Das konkrete Geschäft verstößt gegen die guten Sitten" moralityViolation]

inductive Finding where
  | statutoryNullity | deviatingLegalConsequence | equivalentExecution | equivalentArrest
  | authorityEquivalent | relativeIneffectiveness | outsideProtectedScope | protectedAcquisition
  | powerExclusionIneffective | powerRestrictionIneffective | contractualObligationUnaffected
  | immoralNullity | usuryNullity
  deriving BEq, DecidableEq, Repr

def Finding.text : Finding → String
  | .statutoryNullity => "Nichtigkeit nach § 134 wegen des festgestellten Verbotsverstoßes"
  | .deviatingLegalConsequence => "Das Gesetz sieht für diesen Verstoß eine abweichende Folge vor"
  | .equivalentExecution => "Zwangsvollstreckungsverfügung ist für § 135 der rechtsgeschäftlichen Verfügung gleichgestellt"
  | .equivalentArrest => "Arrestvollziehungsverfügung ist für § 135 der rechtsgeschäftlichen Verfügung gleichgestellt"
  | .authorityEquivalent => "Das zuständig erlassene Verbot ist dem Verbot nach § 135 gleichgestellt"
  | .relativeIneffectiveness => "Die Verfügung ist der bezeichneten geschützten Person gegenüber unwirksam"
  | .outsideProtectedScope => "Gegenüber der bezeichneten Person begründet § 135 keine Unwirksamkeit"
  | .protectedAcquisition => "Entsprechend anwendbarer Erwerbsschutz überwindet die relative Beschränkung"
  | .powerExclusionIneffective => "Das Rechtsgeschäft kann die Verfügungsbefugnis nicht ausschließen"
  | .powerRestrictionIneffective => "Das Rechtsgeschäft kann die Verfügungsbefugnis nicht beschränken"
  | .contractualObligationUnaffected => "§ 137 berührt die Wirksamkeit der schuldrechtlichen Enthaltungsverpflichtung nicht"
  | .immoralNullity => "Nichtigkeit nach § 138 Absatz 1 wegen festgestellten Sittenverstoßes"
  | .usuryNullity => "Nichtigkeit nach § 138 Absatz 2 wegen Wuchers"

private def branch (subject id : String) (sources : List String) (outcome : Finding) (guard : Guard) :
    Branch Finding := { id, sources, subject, outcome, guard }

def statutoryBranches (subject : String) (f : StatutoryFacts) : List (Branch Finding) :=
  [branch subject "p-prohibition-nullity" [statuteId] .statutoryNullity (statutoryNullity f),
    branch subject "p-prohibition-alternative" [statuteId] .deviatingLegalConsequence
      (.all [statutoryViolation f, fact statuteId "Das Gesetz sieht eine andere Folge vor"
        f.legislationProvidesDifferentConsequence])]

def dispositionBranches (subject focus : String) (f : DispositionFacts) : List (Branch Finding) :=
  let disposition := fact relativeId "Über einen bestimmten Gegenstand wurde verfügt" f.disposedOfObject
  let namedScope := subject ++ " gegenüber " ++ focus
  let roleSources := match f.mode with
    | .enforcement | .arrestExecution => [relativeId, executionId]
    | _ => [relativeId]
  [branch subject "p-equivalent-enforcement" [executionId] .equivalentExecution
      (.all [disposition, modeMatches "Zwangsvollstreckungsverfügung" f.mode .enforcement]),
    branch subject "p-equivalent-arrest" [executionId] .equivalentArrest
      (.all [disposition, modeMatches "Arrestvollziehungsverfügung" f.mode .arrestExecution]),
    branch subject "p-authoritative-equivalence" [authorityId, relativeId] .authorityEquivalent
      (authorityEquivalence f.authoritativeProhibition),
    branch namedScope "p-relative-ineffectiveness" (roleSources ++ [authorityId, acquisitionId])
      .relativeIneffectiveness (relativeIneffectiveness f),
    branch namedScope "p-outside-protection" (roleSources ++ [authorityId]) .outsideProtectedScope
      (outsideProtectedScope f),
    branch namedScope "p-relative-acquisition-protection" (roleSources ++ [authorityId, acquisitionId])
      .protectedAcquisition (protectedDerivativeAcquisition f)]

def agreementBranches (power obligation : String) (f : AgreementFacts) : List (Branch Finding) :=
  [branch power "p-power-exclusion" [powerId] .powerExclusionIneffective (exclusionCannotAffectPower f),
    branch power "p-power-restriction" [powerId] .powerRestrictionIneffective (restrictionCannotAffectPower f),
    branch obligation "p-obligation-unaffected" [obligationId] .contractualObligationUnaffected (obligationUnaffected f)]

def ethicalBranches (subject : String) (moralityViolation : Evidence) (usury : UsuryFacts) : List (Branch Finding) :=
  [branch subject "p-immoral-nullity" [moralsId] .immoralNullity (immoralNullity usury.transaction moralityViolation),
    branch subject "p-usury-nullity" [usuryId] .usuryNullity (usuryNullity usury)]

/-- Exclusion from the protected class excludes § 135 ineffectiveness even if
    all other prerequisites are present. -/
theorem outsideClassCannotYieldRelativeIneffectiveness (f : DispositionFacts)
    (outside : f.focusWithinProtectedClass = .no) : (relativeIneffectiveness f).established = false := by
  simp [relativeIneffectiveness, inProtectedClass, fact, outside, Guard.all, Guard.fact, Guard.established]

/-- The § 138 II branch requires a proven striking disproportion independent
    of the chosen kind of exploitation or beneficiary. -/
theorem noDisproportionNoUsury (f : UsuryFacts) (notStriking : f.strikingDisproportion = .no) :
    (usuryNullity f).established = false := by
  simp [usuryNullity, advantageArrangement, fact, notStriking, Guard.all, Guard.fact, Guard.established]

private def ordinaryStatutory : StatutoryFacts := {
  transaction := .yes, statutoryProhibitionApplies := .yes, violation := .yes,
  legislationProvidesDifferentConsequence := .no }

private def differentStatutory : StatutoryFacts := {
  ordinaryStatutory with legislationProvidesDifferentConsequence := .yes }

private def uncertainStatutory : StatutoryFacts := {
  ordinaryStatutory with legislationProvidesDifferentConsequence := .unknown }

private def noAuthoritative : AuthoritativeFacts := {
  issuer := .other, issuedAlienationProhibition := .no, withinCompetence := .no }

private def statutoryRelative : DispositionFacts := {
  mode := .legalTransaction, disposedOfObject := .yes, statutoryAlienationProhibition := .yes,
  statutoryPurposeOnlySpecifiedPersons := .yes, authoritativeProhibition := noAuthoritative,
  violatesProhibition := .yes, focusWithinProtectedClass := .yes,
  acquisition := { derivesFromNonEntitled := .no, correspondingProtectionApplies := .no } }

private def outsideRelative : DispositionFacts := {
  statutoryRelative with focusWithinProtectedClass := .no }

private def unclassifiedRelative : DispositionFacts := {
  statutoryRelative with focusWithinProtectedClass := .unknown }

private def enforceRelative : DispositionFacts := { statutoryRelative with mode := .enforcement }

private def arrestRelative : DispositionFacts := { statutoryRelative with mode := .arrestExecution }

private def unresolvedInsolvency : DispositionFacts := { statutoryRelative with mode := .insolvencyProcedure }

private def derivativeRelative : DispositionFacts := {
  statutoryRelative with
  acquisition := { derivesFromNonEntitled := .yes, correspondingProtectionApplies := .yes } }

private def unresolvedDerivative : DispositionFacts := {
  statutoryRelative with
  acquisition := { derivesFromNonEntitled := .yes, correspondingProtectionApplies := .unknown } }

private def refusedDerivative : DispositionFacts := {
  statutoryRelative with
  acquisition := { derivesFromNonEntitled := .yes, correspondingProtectionApplies := .no } }

private def statutoryOtherPurpose : DispositionFacts := {
  statutoryRelative with statutoryPurposeOnlySpecifiedPersons := .no }

private def judicialRelative : DispositionFacts := {
  statutoryRelative with
  statutoryAlienationProhibition := .no, statutoryPurposeOnlySpecifiedPersons := .no,
  authoritativeProhibition := { issuer := .court, issuedAlienationProhibition := .yes, withinCompetence := .yes } }

private def agencyRelative : DispositionFacts := {
  judicialRelative with authoritativeProhibition := { judicialRelative.authoritativeProhibition with issuer := .authority } }

private def incompetentAgency : DispositionFacts := {
  agencyRelative with authoritativeProhibition := { agencyRelative.authoritativeProhibition with withinCompetence := .no } }

private def unknownCompetence : DispositionFacts := {
  judicialRelative with authoritativeProhibition := { judicialRelative.authoritativeProhibition with withinCompetence := .unknown } }

private def purportedExclusion : AgreementFacts := {
  rightAlienable := .yes, wouldExcludePowerByTransaction := .yes, wouldRestrictPowerByTransaction := .no,
  undertakingNotToDispose := .yes }

private def purportedRestriction : AgreementFacts := {
  purportedExclusion with
  wouldExcludePowerByTransaction := .no, wouldRestrictPowerByTransaction := .yes, undertakingNotToDispose := .no }

private def nonAlienable : AgreementFacts := { purportedExclusion with rightAlienable := .no }

private def noExploitation : Exploitation := { vulnerability := .no, exploitedThisVulnerability := .no }

private def yesExploitation : Exploitation := { vulnerability := .yes, exploitedThisVulnerability := .yes }

private def closedAdvantage : UsuryFacts := {
  transaction := .yes, predicament := noExploitation, inexperience := noExploitation,
  deficientJudgment := noExploitation, significantlyWeakWill := noExploitation,
  benefitAction := .promised, beneficiary := .exploitingParty, letBenefitBePromisedOrGranted := .yes,
  patrimonialAdvantage := .yes, advantageForPerformance := .yes, strikingDisproportion := .yes }

private def exploitationOfPredicament : UsuryFacts := { closedAdvantage with predicament := yesExploitation }

private def exploitationOfInexperience : UsuryFacts := {
  closedAdvantage with inexperience := yesExploitation, benefitAction := .granted, beneficiary := .thirdParty }

private def exploitationOfJudgment : UsuryFacts := {
  closedAdvantage with deficientJudgment := yesExploitation, beneficiary := .thirdParty }

private def exploitationOfWeakWill : UsuryFacts := {
  closedAdvantage with significantlyWeakWill := yesExploitation, benefitAction := .granted }

private def unexploitedPredicament : UsuryFacts := {
  closedAdvantage with predicament := { vulnerability := .yes, exploitedThisVulnerability := .no } }

private def unconnectedVulnerabilities : UsuryFacts := {
  unexploitedPredicament with inexperience := { vulnerability := .no, exploitedThisVulnerability := .yes } }

private def noAssetAdvantage : UsuryFacts := { exploitationOfInexperience with patrimonialAdvantage := .no }

private def notInExchange : UsuryFacts := { exploitationOfJudgment with advantageForPerformance := .no }

private def noStrikingDisproportion : UsuryFacts := { exploitationOfWeakWill with strikingDisproportion := .no }

private def unresolvedRatio : UsuryFacts := { exploitationOfPredicament with strikingDisproportion := .unknown }

private def positionOpen (g : Guard) : Bool := !g.established true && !g.established false

theorem statutoryProhibitionCases :
    (statutoryNullity ordinaryStatutory).established = true ∧
    (statutoryNullity differentStatutory).established = false ∧
    positionOpen (statutoryNullity uncertainStatutory) = true := by decide

theorem relativeScopeCases :
    (relativeIneffectiveness statutoryRelative).established = true ∧
    (outsideProtectedScope outsideRelative).established = true ∧
    (relativeIneffectiveness outsideRelative).established = false ∧
    positionOpen (relativeIneffectiveness unclassifiedRelative) = true ∧
    (relativeIneffectiveness statutoryOtherPurpose).established = false := by decide

theorem enforcementAndArrestCases :
    (relativeIneffectiveness enforceRelative).established = true ∧
    (relativeIneffectiveness arrestRelative).established = true ∧
    positionOpen (relativeIneffectiveness unresolvedInsolvency) = true := by decide

theorem acquisitionProtectionCases :
    (protectedDerivativeAcquisition derivativeRelative).established = true ∧
    (relativeIneffectiveness derivativeRelative).established = false ∧
    positionOpen (relativeIneffectiveness unresolvedDerivative) = true ∧
    (relativeIneffectiveness refusedDerivative).established = true := by decide

theorem authorityCases :
    (authorityEquivalence judicialRelative.authoritativeProhibition).established = true ∧
    (relativeIneffectiveness judicialRelative).established = true ∧
    (relativeIneffectiveness agencyRelative).established = true ∧
    (relativeIneffectiveness incompetentAgency).established = false ∧
    positionOpen (relativeIneffectiveness unknownCompetence) = true := by decide

theorem contractualPowerAndObligationCases :
    (exclusionCannotAffectPower purportedExclusion).established = true ∧
    (obligationUnaffected purportedExclusion).established = true ∧
    (restrictionCannotAffectPower purportedRestriction).established = true ∧
    (obligationUnaffected purportedRestriction).established = false ∧
    (exclusionCannotAffectPower nonAlienable).established = false := by decide

theorem immoralAndUsuryCases :
    (immoralNullity .yes .yes).established = true ∧
    (usuryNullity closedAdvantage).established = false ∧
    (usuryNullity exploitationOfPredicament).established = true ∧
    (usuryNullity exploitationOfInexperience).established = true ∧
    (usuryNullity exploitationOfJudgment).established = true ∧
    (usuryNullity exploitationOfWeakWill).established = true := by decide

theorem limitsOfUsuryCases :
    (usuryNullity unexploitedPredicament).established = false ∧
    (usuryNullity unconnectedVulnerabilities).established = false ∧
    (usuryNullity noAssetAdvantage).established = false ∧
    (usuryNullity notInExchange).established = false ∧
    (usuryNullity noStrikingDisproportion).established = false ∧
    positionOpen (usuryNullity unresolvedRatio) = true := by decide

private def reported (rs : List (Branch Finding)) (outcome : Finding) : Bool :=
  rs.any fun b => b.outcome == outcome && b.supported

theorem exportedFindingsWitnessed :
    reported (statutoryBranches "Geschäft" ordinaryStatutory) .statutoryNullity = true ∧
    reported (dispositionBranches "Verfügung" "Person" enforceRelative) .equivalentExecution = true ∧
    reported (dispositionBranches "Verfügung" "Person" outsideRelative) .relativeIneffectiveness = false ∧
    reported (agreementBranches "Recht" "Verpflichtung" purportedExclusion) .contractualObligationUnaffected = true ∧
    reported (ethicalBranches "Geschäft" .unknown exploitationOfInexperience) .usuryNullity = true := by decide

private def exampleCase (id description : String) (bs : List (Branch Finding))
    (issues : List String := []) : PackageCase :=
  { id, description, findings := bs.map (Branch.map Finding.text), issues }

private def statutoryCase (id text : String) (f : StatutoryFacts) : PackageCase :=
  exampleCase id text (statutoryBranches "Rechtsgeschäft X" f)

private def dispositionCase (id text : String) (f : DispositionFacts) (issues : List String := []) :
    PackageCase :=
  exampleCase id text (dispositionBranches "Verfügung über Gegenstand X" "Person P" f) issues

private def agreementCase (id text : String) (f : AgreementFacts) : PackageCase :=
  exampleCase id text (agreementBranches "Verfügungsbefugnis am Recht R" "Enthaltungsverpflichtung zu R" f)

private def moralCase (id text : String) (f : UsuryFacts) (violation : Evidence := .unknown) : PackageCase :=
  exampleCase id text (ethicalBranches "Rechtsgeschäft X" violation f)

def package : Package := {
  id := "prohibitions", title := "Gesetzliche und rechtsgeschäftliche Verbote sowie Sittenwidrigkeit nach §§ 134–138 BGB", cases := [
    statutoryCase "V-STATUTORY" "Ein Rechtsgeschäft verstößt gegen ein anwendbares gesetzliches Verbot. Das Gesetz sieht keine abweichende Folge vor." ordinaryStatutory,
    statutoryCase "V-STATUTORY-OTHER" "Gleicher Verbotsverstoß mit ausdrücklich festgestellter anderer gesetzlicher Rechtsfolge." differentStatutory,
    statutoryCase "V-STATUTORY-OPEN" "Der Verstoß steht fest. Eine abweichende gesetzliche Rechtsfolge ist ungeklärt." uncertainStatutory,
    dispositionCase "V-RELATIVE" "Das Veräußerungsverbot schützt nur bestimmte Personen. P gehört dazu. Ein entsprechender Erwerbsschutz fehlt." statutoryRelative,
    dispositionCase "V-OUTSIDER" "P gehört ausdrücklich nicht zum Schutzkreis des verletzten Veräußerungsverbots." outsideRelative,
    dispositionCase "V-PROTECTION-OPEN" "Die Zugehörigkeit von P zum Schutzkreis des verletzten Verbots ist offen." unclassifiedRelative,
    dispositionCase "V-ENFORCEMENT" "Die verbotswidrige Verfügung erfolgt im Zwangsvollstreckungsverfahren. P fällt in den Schutzkreis." enforceRelative,
    dispositionCase "V-ARREST" "Die verbotswidrige Verfügung erfolgt bei der Arrestvollziehung. P ist geschützt." arrestRelative,
    dispositionCase "V-INSOLVENCY-OPEN" "Die Bezeichnung Insolvenzverfahren legt die Verfügungsart und die Wirkung des Verbots noch nicht fest." unresolvedInsolvency
      ["§ 135 Absatz 1 Satz 2 nennt Zwangsvollstreckung und Arrestvollziehung. Maßgebliche Wirkungen des Insolvenzrechts erfordern eine gesonderte Prüfung, insbesondere der einschlägigen Erwerbs- und Verfügungsvorschriften."],
    dispositionCase "V-ACQUISITION" "Der Erwerber leitet das Recht von einem hinsichtlich der Verfügung Nichtberechtigten her. Eine konkret geprüfte Schutzvorschrift greift." derivativeRelative,
    dispositionCase "V-ACQUISITION-OPEN" "Die Rechtsherleitung steht fest. Die konkret entsprechend anwendbare Schutzvorschrift ist ungeprüft." unresolvedDerivative,
    dispositionCase "V-ACQUISITION-DECLINED" "Rechtsherleitung steht fest. Die einschlägige Erwerbsschutzvorschrift schützt den Erwerber im konkreten Fall ausdrücklich nicht." refusedDerivative,
    dispositionCase "V-PURPOSE-OTHER" "Das gesetzliche Verbot schützt ausdrücklich nicht allein bestimmte Personen. Es liegt kein gerichtliches oder behördliches Ersatzverbot vor." statutoryOtherPurpose,
    dispositionCase "V-COURT" "Ein zuständiges Gericht erlässt das verletzte Veräußerungsverbot zum Schutz von P." judicialRelative,
    dispositionCase "V-AGENCY" "Eine zuständige Behörde erlässt das verletzte Veräußerungsverbot zum Schutz von P." agencyRelative,
    dispositionCase "V-AGENCY-INCOMPETENT" "Die Behörde erließ das Verbot außerhalb ihrer Zuständigkeit. Ein gesetzliches Veräußerungsverbot fehlt." incompetentAgency,
    dispositionCase "V-COMPETENCE-OPEN" "Ein Gericht erließ ein Veräußerungsverbot. Seine Zuständigkeit ist offen." unknownCompetence,
    agreementCase "V-POWER-EXCLUDE" "Die Vereinbarung soll die Verfügungsbefugnis am veräußerlichen Recht ausschließen. Sie enthält eine Enthaltungsverpflichtung." purportedExclusion,
    agreementCase "V-POWER-LIMIT" "Ein Rechtsgeschäft soll die Verfügungsbefugnis am veräußerlichen Recht beschränken. Eine Enthaltungsverpflichtung fehlt." purportedRestriction,
    agreementCase "V-NONALIENABLE" "Das von der rechtsgeschäftlichen Klausel betroffene Recht ist ausdrücklich unveräußerlich." nonAlienable,
    moralCase "V-IMMORAL" "Ein Rechtsgeschäft verstößt nach gesonderter Beurteilung gegen die guten Sitten. Eine vom Gesetz genannte Ausbeutung ist ausgeschlossen." closedAdvantage .yes,
    moralCase "V-USURY-PREDICAMENT" "Ausbeutung einer Zwangslage führt zu einem auffällig unverhältnismäßigen versprochenen Vermögensvorteil für den Ausbeutenden." exploitationOfPredicament,
    moralCase "V-USURY-INEXPERIENCE" "Unter Ausbeutung der Unerfahrenheit lässt der Handelnde einem Dritten einen auffällig unverhältnismäßigen Vermögensvorteil gewähren." exploitationOfInexperience,
    moralCase "V-USURY-JUDGMENT" "Unter Ausbeutung fehlenden Urteilsvermögens lässt sich der Handelnde einen auffällig unverhältnismäßigen Vorteil für einen Dritten versprechen." exploitationOfJudgment,
    moralCase "V-USURY-WEAK-WILL" "Die erhebliche Willensschwäche wird ausgenutzt. Der Ausbeutende lässt sich den auffällig unverhältnismäßigen Vermögensvorteil gewähren." exploitationOfWeakWill,
    moralCase "V-USURY-NO-EXPLOITATION" "Die Zwangslage und der auffällig überhöhte Vorteil sind festgestellt. Die Zwangslage wurde ausdrücklich nicht ausgebeutet." unexploitedPredicament,
    moralCase "V-USURY-NO-MATCH" "Die festgestellte Zwangslage wurde nicht ausgenutzt. Die nur vermeintlich ausgenutzte Unerfahrenheit liegt ausdrücklich nicht vor." unconnectedVulnerabilities,
    moralCase "V-USURY-NO-ASSET" "Der versprochene oder gewährte Vorteil hat ausdrücklich keinen Vermögenswert." noAssetAdvantage,
    moralCase "V-USURY-NO-EXCHANGE" "Der Vorteil wurde ausdrücklich nicht für die bezeichnete Leistung erlangt." notInExchange,
    moralCase "V-USURY-PROPORTION" "Der festgestellte Vermögensvorteil steht ausdrücklich in keinem auffälligen Missverhältnis zur Leistung." noStrikingDisproportion,
    moralCase "V-USURY-RATIO-OPEN" "Der Umfang eines konkreten Missverhältnisses zwischen Vorteil und Leistung ist offen." unresolvedRatio] }

end GermanLegalLean.BGB.Prohibitions
