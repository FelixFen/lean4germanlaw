import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.BGB.PerformanceStandards

def impossibleSource := "bgb.275.1.1.impossibility"
def effortSource := "bgb.275.2.1.disproportionate-effort"
def weighSource := "bgb.275.2.2.responsibility-in-balancing"
def personalSource := "bgb.275.3.1.personal-performance"
def consequencesSource := "bgb.275.4.1.creditor-rights"
def faultSource := "bgb.276.1.1.standard-of-responsibility"
def capacitySource := "bgb.276.1.2.responsibility-capacity"
def careSource := "bgb.276.2.1.negligence"
def advanceReleaseSource := "bgb.276.3.1.advance-release"
def ordinaryCareSource := "bgb.277.1.gross-negligence"
def otherFaultSource := "bgb.278.1.attributed-fault"
def specialReleaseSource := "bgb.278.2.advance-release-reference"

inductive Effect where
  | primaryClaimExcluded | mayRefuseForEffort | mayRefusePersonalPerformance
  | considerResponsibility | assessCreditorRights | defaultFaultStandard | correspondingCapacityRules
  | negligence | responsibleForFault | advanceReleaseUnavailable | grossNegligenceNotExcused
  | otherFaultAttributed | advanceReleaseRuleInapplicable
  deriving Repr

def Effect.text : Effect → String
  | .primaryClaimExcluded => "Der Leistungsanspruch ist im bezeichneten Umfang ausgeschlossen."
  | .mayRefuseForEffort => "Der Schuldner kann wegen groben Aufwandmissverhältnisses die bezeichnete Leistung verweigern."
  | .mayRefusePersonalPerformance => "Der Schuldner kann die unzumutbare persönliche Leistung verweigern."
  | .considerResponsibility => "Bei der Zumutbarkeitsprüfung ist zu berücksichtigen, ob der Schuldner das Leistungshindernis zu vertreten hat."
  | .assessCreditorRights => "Für die Rechte des Gläubigers sind §§ 280, 283–285, 311a und 326 zu prüfen."
  | .defaultFaultStandard => "Der gesetzliche Regelmaßstab erfasst Vorsatz und Fahrlässigkeit."
  | .correspondingCapacityRules => "§§ 827 und 828 sind für die Verantwortlichkeit entsprechend anzuwenden."
  | .negligence => "Die im Verkehr erforderliche Sorgfalt wurde außer Acht gelassen. Fahrlässigkeit ist insoweit belegt."
  | .responsibleForFault => "Der Schuldner hat dieses Verhalten im Regelmaßstab zu vertreten."
  | .advanceReleaseUnavailable => "Ein Erlass der Haftung für eigenen Vorsatz im Voraus ist ausgeschlossen."
  | .grossNegligenceNotExcused => "Die Sorgfalt in eigenen Angelegenheiten befreit nicht von Haftung für grobe Fahrlässigkeit."
  | .otherFaultAttributed => "Das bezeichnete fremde Verschulden wird dem Schuldner im Umfang der eigenen Verantwortung zugerechnet."
  | .advanceReleaseRuleInapplicable => "§ 276 Abs. 3 findet auf diese Zurechnung nach § 278 keine Anwendung."

structure PerformanceFacts where
  claim : String := "Leistungsanspruch P"
  dutyScope : Evidence := .unknown
  impossibleForDebtor : Evidence := .unknown
  impossibleForAnyone : Evidence := .unknown
  effortReviewRelevant : Evidence := .unknown
  grossDisproportionDulyBalanced : Evidence := .unknown
  personalPerformanceOwed : Evidence := .unknown
  personalEffortUnreasonable : Evidence := .unknown
  refusalExercised : Evidence := .unknown
  deriving Repr

def performanceRules (facts : PerformanceFacts) : List (Branch Effect) :=
  let base := Guard.fact "Leistungsanspruch und betroffener Umfang sind bestimmt"
    facts.dutyScope [impossibleSource]
  let impossible := Guard.all [base, .any [
    .fact "Leistung ist für den Schuldner unmöglich" facts.impossibleForDebtor [impossibleSource],
    .fact "Leistung ist für jedermann unmöglich" facts.impossibleForAnyone [impossibleSource]]]
  let effortReview := Guard.all [base,
    .fact "Zumutbarkeit des Aufwands für den Schuldner ist zu prüfen" facts.effortReviewRelevant [weighSource]]
  let disproportional := Guard.all [effortReview,
    .fact "Grobes Missverhältnis nach Abwägung von Aufwand und Leistungsinteresse unter Beachtung des Schuldverhältnisses, Treu und Glauben und Verantwortlichkeit"
      facts.grossDisproportionDulyBalanced [effortSource, weighSource]]
  let personal := Guard.all [base,
    .fact "Leistung ist persönlich geschuldet" facts.personalPerformanceOwed [personalSource],
    .fact "Leistung nach Abwägung des persönlichen Hindernisses und des Leistungsinteresses unzumutbar"
      facts.personalEffortUnreasonable [personalSource]]
  let exercised := Guard.all [.any [disproportional, personal],
    .fact "Schuldner hat das einschlägige Leistungsverweigerungsrecht ausgeübt"
      facts.refusalExercised [consequencesSource]]
  [⟨"performance-claim-excluded", [impossibleSource], facts.claim, .primaryClaimExcluded, impossible, none⟩,
   ⟨"performance-refusal-effort", [effortSource, weighSource], facts.claim, .mayRefuseForEffort, disproportional, none⟩,
   ⟨"effort-must-consider-responsibility", [weighSource], facts.claim, .considerResponsibility, effortReview, none⟩,
   ⟨"performance-refusal-personal", [personalSource], facts.claim, .mayRefusePersonalPerformance, personal, none⟩,
   ⟨"creditor-remedies-after-performance-bar", [consequencesSource], facts.claim, .assessCreditorRights,
      .any [impossible, exercised], none⟩]

inductive ConductRole where
  | legalRepresentative | usedForPerformance | other
  deriving Repr

structure OtherConduct where
  person : String
  role : ConductRole
  relatesToObligation : Evidence := .unknown
  attributableAsOwn : Evidence := .unknown
  deriving Repr

structure ResponsibilityFacts where
  debtor : String := "Schuldner S"
  obligationEstablished : Evidence := .unknown
  differentStandard : Evidence := .unknown
  personalResponsibilityCapacity : Evidence := .unknown
  intent : Evidence := .unknown
  lackedRequiredCare : Evidence := .unknown
  ownCareStandard : Evidence := .unknown
  grossNegligence : Evidence := .unknown
  advanceReleaseOwnIntent : Evidence := .unknown
  otherConduct : Option OtherConduct := none
  deriving Repr

def responsibilityRules (facts : ResponsibilityFacts) : List (Branch Effect) :=
  let base := Guard.fact "Das bezeichnete Schuldverhältnis und die Verantwortlichkeitsfrage stehen fest"
    facts.obligationEstablished [faultSource]
  let defaultStandard := Guard.all [base, .deny (.fact
    "Ein strengerer oder milderer Maßstab ist bestimmt oder ergibt sich aus dem Schuldverhältnis"
    facts.differentStandard [faultSource])]
  let negligent := Guard.all [base,
    .fact "Die im Verkehr erforderliche Sorgfalt wurde außer Acht gelassen" facts.lackedRequiredCare [careSource]]
  [⟨"responsibility-default-standard", [faultSource], facts.debtor, .defaultFaultStandard, defaultStandard, none⟩,
   ⟨"responsibility-capacity-reference", [capacitySource], facts.debtor, .correspondingCapacityRules, base, none⟩,
   ⟨"negligence-required-care", [careSource], facts.debtor, .negligence, negligent, none⟩,
   ⟨"responsible-under-default-standard", [faultSource, capacitySource, careSource], facts.debtor,
      .responsibleForFault, .all [defaultStandard,
        .fact "Maßgebliche Verantwortlichkeitsfähigkeit gemäß entsprechender Anwendung von §§ 827 und 828 belegt"
          facts.personalResponsibilityCapacity [capacitySource],
        .any [.fact "Der Schuldner handelte vorsätzlich" facts.intent [faultSource], negligent]], none⟩,
   ⟨"advance-release-own-intent-unavailable", [advanceReleaseSource], facts.debtor, .advanceReleaseUnavailable,
      .all [base, .fact "Erlass sollte im Voraus die Haftung für eigenen Vorsatz erfassen"
        facts.advanceReleaseOwnIntent [advanceReleaseSource]], none⟩,
   ⟨"own-care-does-not-excuse-gross-negligence", [ordinaryCareSource], facts.debtor, .grossNegligenceNotExcused,
      .all [base, .fact "Es gilt die Sorgfalt in eigenen Angelegenheiten"
        facts.ownCareStandard [ordinaryCareSource],
        .fact "Grobes Außerachtlassen der erforderlichen Sorgfalt ist für den Fall belegt"
          facts.grossNegligence [ordinaryCareSource]], none⟩] ++
  facts.otherConduct.toList.flatMap fun conduct =>
    let attributionScope := Guard.all [base,
      .check "Bezeichnete Person ist gesetzlicher Vertreter oder zur Erfüllung eingesetzte Person"
        (!conduct.person.isEmpty && match conduct.role with
          | .legalRepresentative | .usedForPerformance => true | .other => false),
      .fact "Das Verhalten der bezeichneten Person gehört zur betreffenden Verbindlichkeit"
        conduct.relatesToObligation [otherFaultSource]]
    [⟨"attribution-of-fault-of-others", [otherFaultSource], facts.debtor, .otherFaultAttributed,
        .all [attributionScope, .fact "Das festgestellte Verschulden wäre im gleichen Umfang als eigenes zu vertreten"
          conduct.attributableAsOwn [otherFaultSource]], none⟩,
     ⟨"attributed-fault-no-application-of-advance-release-rule", [specialReleaseSource], facts.debtor,
        .advanceReleaseRuleInapplicable, attributionScope, none⟩]

private def performance : PerformanceFacts := { dutyScope := .yes }
private def disproportionate : PerformanceFacts := {
  performance with
  impossibleForDebtor := .no
  impossibleForAnyone := .no
  effortReviewRelevant := .yes
  grossDisproportionDulyBalanced := .yes
  refusalExercised := .no }
private def responsible : ResponsibilityFacts := {
  obligationEstablished := .yes
  differentStandard := .no
  personalResponsibilityCapacity := .yes
  lackedRequiredCare := .yes }

private def has (rules : List (Branch Effect)) (id : String) : Bool :=
  rules.any (fun branch => branch.id == id && branch.supported)

private def openIn (rules : List (Branch Effect)) (id : String) : Bool :=
  rules.any (fun branch => branch.id == id && !branch.supported && !branch.guard.established false)

theorem impossibilityAndRefusalCases :
    has (performanceRules { performance with impossibleForAnyone := .yes }) "performance-claim-excluded" = true ∧
    has (performanceRules disproportionate) "performance-refusal-effort" = true ∧
    has (performanceRules disproportionate) "performance-claim-excluded" = false ∧
    has (performanceRules { performance with personalPerformanceOwed := .yes, personalEffortUnreasonable := .yes })
      "performance-refusal-personal" = true ∧
    openIn (performanceRules { performance with effortReviewRelevant := .yes }) "performance-refusal-effort" = true ∧
    has (performanceRules { performance with
      personalPerformanceOwed := .yes
      personalEffortUnreasonable := .yes
      refusalExercised := .yes }) "creditor-remedies-after-performance-bar" = true := by decide

theorem responsibilityCases :
    has (responsibilityRules responsible) "responsible-under-default-standard" = true ∧
    has (responsibilityRules { responsible with differentStandard := .yes }) "responsibility-default-standard" = false ∧
    openIn (responsibilityRules { responsible with personalResponsibilityCapacity := .unknown })
      "responsible-under-default-standard" = true ∧
    has (responsibilityRules { responsible with advanceReleaseOwnIntent := .yes })
      "advance-release-own-intent-unavailable" = true ∧
    has (responsibilityRules { responsible with differentStandard := .yes, ownCareStandard := .yes, grossNegligence := .yes })
      "own-care-does-not-excuse-gross-negligence" = true := by decide

theorem thirdPartyCases :
    has (responsibilityRules { responsible with otherConduct := some ⟨"H", .usedForPerformance, .yes, .yes⟩ })
      "attribution-of-fault-of-others" = true ∧
    has (responsibilityRules { responsible with otherConduct := some ⟨"H", .legalRepresentative, .yes, .yes⟩ })
      "attributed-fault-no-application-of-advance-release-rule" = true ∧
    has (responsibilityRules { responsible with otherConduct := some ⟨"H", .other, .yes, .yes⟩ })
      "attribution-of-fault-of-others" = false ∧
    openIn (responsibilityRules { responsible with otherConduct := some ⟨"H", .usedForPerformance, .unknown, .yes⟩ })
      "attribution-of-fault-of-others" = true := by decide

private def demo (id description : String) (rules : List (Branch Effect)) : PackageCase :=
  { id, description, findings := rules.map (Branch.map Effect.text) }

def package : Package := {
  id := "performance-standards"
  title := "Leistungshindernisse und Verantwortlichkeit (§§ 275–278 BGB)"
  cases := [
    demo "S-unmoeglich" "Der bezeichnete Teil der Leistung ist für jedermann unmöglich."
      (performanceRules { performance with impossibleForAnyone := .yes }),
    demo "S-aufwand" "Die gesetzlich geforderte Abwägung ergibt ein grobes Missverhältnis. Der Schuldner hat die Verweigerung noch nicht erklärt."
      (performanceRules disproportionate),
    demo "S-aufwand-offen" "Die Zumutbarkeit des Aufwands ist zu prüfen. Das Ergebnis der Abwägung bleibt offen."
      (performanceRules { performance with effortReviewRelevant := .yes }),
    demo "S-persoenlich" "Die persönlich geschuldete Leistung ist nach Abwägung unzumutbar. Der Schuldner verweigert sie."
      (performanceRules { performance with
        personalPerformanceOwed := .yes
        personalEffortUnreasonable := .yes
        refusalExercised := .yes }),
    demo "S-sorgfalt" "Der Schuldner lässt im Regelregime die im Verkehr erforderliche Sorgfalt außer Acht und ist verantwortlich."
      (responsibilityRules responsible),
    demo "S-garantie" "Das Schuldverhältnis enthält aus einer Garantie einen abweichenden Haftungsmaßstab."
      (responsibilityRules { responsible with differentStandard := .yes }),
    demo "S-verantwortlichkeit-offen" "Die Sorgfaltspflichtverletzung ist belegt. Die Verantwortlichkeitsfähigkeit bleibt offen."
      (responsibilityRules { responsible with personalResponsibilityCapacity := .unknown }),
    demo "S-vorsatz-erlass" "Ein Erlass der Haftung für eigenen Vorsatz wird im Voraus vereinbart."
      (responsibilityRules { responsible with advanceReleaseOwnIntent := .yes }),
    demo "S-eigene-angelegenheiten" "Der Schuldner hat nur für eigenübliche Sorgfalt einzustehen. Er handelt grob fahrlässig."
      (responsibilityRules { responsible with differentStandard := .yes, ownCareStandard := .yes, grossNegligence := .yes }),
    demo "S-erfuellungshelfer" "Eine zur Erfüllung eingesetzte Person handelt schuldhaft bei der bezeichneten Verbindlichkeit."
      (responsibilityRules { responsible with otherConduct := some ⟨"Person H", .usedForPerformance, .yes, .yes⟩ }),
    demo "S-gesetzliche-vertretung" "Ein gesetzlicher Vertreter handelt schuldhaft im Zusammenhang mit der bezeichneten Verbindlichkeit."
      (responsibilityRules { responsible with otherConduct := some ⟨"Person H", .legalRepresentative, .yes, .yes⟩ }),
    demo "S-fremd-ohne-bezug" "Die Person ist weder gesetzlicher Vertreter noch zur Erfüllung eingesetzt."
      (responsibilityRules { responsible with otherConduct := some ⟨"Person H", .other, .yes, .yes⟩ }),
    demo "S-fremd-bezug-offen" "Ob das Verschulden der zur Erfüllung eingesetzten Person die bezeichnete Verbindlichkeit betrifft, ist ungeklärt."
      (responsibilityRules { responsible with otherConduct := some ⟨"Person H", .usedForPerformance, .unknown, .yes⟩ })] }

end GermanLegalLean.BGB.PerformanceStandards
