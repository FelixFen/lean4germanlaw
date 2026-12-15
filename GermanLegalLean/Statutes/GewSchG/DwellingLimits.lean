import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.GewSchG.DwellingLimits

open BGB (Branch Package PackageCase)

abbrev jointSource := "gewschg.2.2.limit-if-joint-ownership-or-joint-tenancy"
abbrev sixMonthsSource := "gewschg.2.2.perpetrator-right-max-six-months"
abbrev extensionSource := "gewschg.2.2.extension-max-further-six-months"
abbrev correspondingSource := "gewschg.2.2.corresponding-wohnungseigentum-dauerwohnrecht-wohnrecht"
abbrev excludedSource := "gewschg.2.3.claim-excluded-cases"
abbrev noFurtherSource := "gewschg.2.3.exclusion-no-further-injuries-unless-severity"
abbrev lateDemandSource := "gewschg.2.3.exclusion-no-timely-written-demand-three-months"
abbrev seriousInterestsSource := "gewschg.2.3.exclusion-perpetrator-very-serious-interests"
abbrev assignedSource := "gewschg.2.4.dwelling-assigned-for-use"
abbrev obstructSource := "gewschg.2.4.perpetrator-must-not-obstruct-use"
abbrev compensationSource := "gewschg.2.5.compensation-if-equitable"

structure Facts where
  injured : String
  perpetrator : String
  jointOwnershipOrTenancy : Evidence := .unknown
  perpetratorOrThirdRightAloneOrJoint : Evidence := .unknown
  correspondingRightTypePresent : Evidence := .unknown
  couldNotObtainOtherAdequateHousing : Evidence := .unknown
  overridingInterestsOpposeExtension : Evidence := .unknown
  furtherInjuriesNotFeared : Evidence := .unknown
  cohabitationUnreasonableDueToSeverity : Evidence := .unknown
  perpetratorVerySeriousInterestsOppose : Evidence := .unknown
  dwellingAssigned : Evidence := .unknown
  suitableToObstructUse : Evidence := .unknown
  compensationEquitable : Evidence := .unknown
  firstPeriodMonths : Nat := 6
  extensionMonths : Nat := 0
  monthsToWrittenDemand : Nat := 0
  writtenDemandGiven : Bool := true
  deriving Repr

def firstWithinLimit (f : Facts) : Bool := f.firstPeriodMonths ≤ 6

def extensionWithinLimit (f : Facts) : Bool := f.extensionMonths ≤ 6

def totalMonths (f : Facts) : Nat := f.firstPeriodMonths + f.extensionMonths

def timelyWrittenDemand (f : Facts) : Bool :=
  f.writtenDemandGiven && f.monthsToWrittenDemand ≤ 3

def Facts.limitJoint (f : Facts) : Guard := .all [
  .fact "Der verletzten Person steht mit dem Täter das Eigentum, das Erbbaurecht oder der Nießbrauch an dem Grundstück, auf dem sich die Wohnung befindet, zu oder sie hat mit dem Täter die Wohnung gemietet"
    f.jointOwnershipOrTenancy [jointSource]]

def Facts.sixMonthsLimited (f : Facts) : Guard := .all [
  .fact "Dem Täter steht allein oder gemeinsam mit einem Dritten das Eigentum, das Erbbaurecht oder der Nießbrauch an dem Grundstück zu oder er hat die Wohnung allein oder gemeinsam mit einem Dritten gemietet"
    f.perpetratorOrThirdRightAloneOrJoint [sixMonthsSource],
  .check "Die Wohnungsüberlassung ist auf höchstens sechs Monate befristet" (firstWithinLimit f)]

def Facts.extensionLimited (f : Facts) : Guard := .all [
  .fact "Die verletzte Person konnte innerhalb der gerichtlich bestimmten Frist anderen angemessenen Wohnraum zu zumutbaren Bedingungen nicht beschaffen"
    f.couldNotObtainOtherAdequateHousing [extensionSource],
  .deny (.fact "Überwiegende Belange des Täters oder des Dritten stehen der Verlängerung entgegen"
    f.overridingInterestsOpposeExtension [extensionSource]),
  .check "Die Frist wird um höchstens weitere sechs Monate verlängert" (extensionWithinLimit f),
  .check "Die Gesamtüberlassung beträgt höchstens zwölf Monate" (totalMonths f ≤ 12)]

def Facts.correspondingRights (f : Facts) : Guard := .all [
  .fact "Es liegt Wohnungseigentum, ein Dauerwohnrecht oder ein dingliches Wohnrecht vor"
    f.correspondingRightTypePresent [correspondingSource]]

def Facts.exclusionNoFurtherInjuries (f : Facts) : Guard := .all [
  .fact "Weitere Verletzungen sind nicht zu besorgen" f.furtherInjuriesNotFeared [noFurtherSource],
  .deny (.fact "Der verletzten Person ist das weitere Zusammenleben mit dem Täter wegen der Schwere der Tat nicht zuzumuten"
    f.cohabitationUnreasonableDueToSeverity [noFurtherSource])]

def Facts.exclusionLateDemand (f : Facts) : Guard := .all [
  .deny (.check "Die verletzte Person hat innerhalb von drei Monaten nach der Tat die Überlassung der Wohnung schriftlich vom Täter verlangt"
    (timelyWrittenDemand f))]

def Facts.exclusionSeriousInterests (f : Facts) : Guard := .all [
  .fact "Der Überlassung der Wohnung an die verletzte Person stehen besonders schwerwiegende Belange des Täters entgegen"
    f.perpetratorVerySeriousInterestsOppose [seriousInterestsSource]]

def Facts.mustNotObstruct (f : Facts) : Guard := .all [
  .fact "Der verletzten Person ist die Wohnung zur Benutzung überlassen worden" f.dwellingAssigned [assignedSource],
  .fact "Die Handlung des Täters ist geeignet, die Ausübung dieses Nutzungsrechts zu erschweren oder zu vereiteln"
    f.suitableToObstructUse [obstructSource]]

def Facts.compensationDue (f : Facts) : Guard := .all [
  .fact "Eine Vergütung für die Nutzung entspricht der Billigkeit" f.compensationEquitable [compensationSource]]

def Facts.findings (f : Facts) : List (Branch String) :=
  [⟨"gewschg-2-limit-joint", [jointSource], f.injured,
     "Die Dauer der Überlassung der Wohnung ist zu befristen.", f.limitJoint, none⟩,
   ⟨"gewschg-2-six-months", [sixMonthsSource], f.injured,
     s!"Das Gericht hat die Wohnungsüberlassung an die verletzte Person auf die Dauer von höchstens sechs Monaten zu befristen (hier {f.firstPeriodMonths} Monate).", f.sixMonthsLimited, none⟩,
   ⟨"gewschg-2-extension", [extensionSource], f.injured,
     s!"Das Gericht kann die Frist um höchstens weitere sechs Monate verlängern (hier {f.extensionMonths} Monate, insgesamt {totalMonths f} Monate).", f.extensionLimited, none⟩,
   ⟨"gewschg-2-corresponding-rights", [correspondingSource], f.injured,
     "Die Sätze 1 bis 3 gelten entsprechend für das Wohnungseigentum, das Dauerwohnrecht und das dingliche Wohnrecht.", f.correspondingRights, none⟩,
   ⟨"gewschg-2-exclusion-no-further", [excludedSource, noFurtherSource], f.injured,
     "Der Anspruch nach Absatz 1 ist ausgeschlossen, wenn weitere Verletzungen nicht zu besorgen sind, es sei denn, dass der verletzten Person das weitere Zusammenleben mit dem Täter wegen der Schwere der Tat nicht zuzumuten ist.", f.exclusionNoFurtherInjuries, none⟩,
   ⟨"gewschg-2-exclusion-late-demand", [excludedSource, lateDemandSource], f.injured,
     s!"Der Anspruch nach Absatz 1 ist ausgeschlossen, weil die Überlassung der Wohnung nicht innerhalb von drei Monaten schriftlich verlangt wurde (hier {f.monthsToWrittenDemand} Monate).", f.exclusionLateDemand, none⟩,
   ⟨"gewschg-2-exclusion-serious-interests", [excludedSource, seriousInterestsSource], f.injured,
     "Der Anspruch nach Absatz 1 ist ausgeschlossen, soweit der Überlassung der Wohnung an die verletzte Person besonders schwerwiegende Belange des Täters entgegenstehen.", f.exclusionSeriousInterests, none⟩,
   ⟨"gewschg-2-no-obstruct", [assignedSource, obstructSource], f.injured,
     "Der Täter hat alles zu unterlassen, was geeignet ist, die Ausübung dieses Nutzungsrechts zu erschweren oder zu vereiteln.", f.mustNotObstruct, none⟩,
   ⟨"gewschg-2-compensation", [compensationSource], f.injured,
     "Der Täter kann von der verletzten Person eine Vergütung für die Nutzung verlangen, soweit dies der Billigkeit entspricht.", f.compensationDue, none⟩]

namespace Examples

def base : Facts := { injured := "Anna Verletzte", perpetrator := "Tim Täter" }

theorem six_months_plus_further_six_months_is_twelve :
    totalMonths { base with firstPeriodMonths := 6, extensionMonths := 6 } = 12 ∧
    firstWithinLimit { base with firstPeriodMonths := 6 } ∧
    ¬ firstWithinLimit { base with firstPeriodMonths := 7 } ∧
    extensionWithinLimit { base with extensionMonths := 6 } ∧
    ¬ extensionWithinLimit { base with extensionMonths := 7 } := by decide

theorem timely_written_demand_within_three_months :
    timelyWrittenDemand { base with monthsToWrittenDemand := 3, writtenDemandGiven := true } ∧
    ¬ timelyWrittenDemand { base with monthsToWrittenDemand := 4 } ∧
    ¬ timelyWrittenDemand { base with monthsToWrittenDemand := 1, writtenDemandGiven := false } := by decide

theorem limit_and_corresponding_branches_supported_and_refuted :
    ({ base with jointOwnershipOrTenancy := .yes } : Facts).limitJoint.established ∧
    ({ base with jointOwnershipOrTenancy := .no } : Facts).limitJoint.established false ∧
    ({ base with correspondingRightTypePresent := .yes } : Facts).correspondingRights.established ∧
    ({ base with correspondingRightTypePresent := .no } : Facts).correspondingRights.established false := by decide

theorem six_months_branch_within_limit_and_too_long_refuted :
    ({ base with perpetratorOrThirdRightAloneOrJoint := .yes, firstPeriodMonths := 6 } : Facts).sixMonthsLimited.established ∧
    ({ base with perpetratorOrThirdRightAloneOrJoint := .yes, firstPeriodMonths := 7 } : Facts).sixMonthsLimited.established false := by decide

theorem extension_branch_supported_and_refuted :
    ({ base with couldNotObtainOtherAdequateHousing := .yes, overridingInterestsOpposeExtension := .no, firstPeriodMonths := 6, extensionMonths := 6 } : Facts).extensionLimited.established ∧
    ({ base with couldNotObtainOtherAdequateHousing := .yes, overridingInterestsOpposeExtension := .no, firstPeriodMonths := 6, extensionMonths := 7 } : Facts).extensionLimited.established false ∧
    ({ base with couldNotObtainOtherAdequateHousing := .yes, overridingInterestsOpposeExtension := .yes, firstPeriodMonths := 6, extensionMonths := 6 } : Facts).extensionLimited.established false := by decide

theorem exclusion_branches_supported_and_refuted :
    ({ base with furtherInjuriesNotFeared := .yes, cohabitationUnreasonableDueToSeverity := .no } : Facts).exclusionNoFurtherInjuries.established ∧
    ({ base with furtherInjuriesNotFeared := .yes, cohabitationUnreasonableDueToSeverity := .yes } : Facts).exclusionNoFurtherInjuries.established false ∧
    ({ base with monthsToWrittenDemand := 4 } : Facts).exclusionLateDemand.established ∧
    ({ base with monthsToWrittenDemand := 3, writtenDemandGiven := true } : Facts).exclusionLateDemand.established false ∧
    ({ base with perpetratorVerySeriousInterestsOppose := .yes } : Facts).exclusionSeriousInterests.established ∧
    ({ base with perpetratorVerySeriousInterestsOppose := .no } : Facts).exclusionSeriousInterests.established false := by decide

theorem no_obstruct_and_compensation_branches :
    ({ base with dwellingAssigned := .yes, suitableToObstructUse := .yes } : Facts).mustNotObstruct.established ∧
    ({ base with dwellingAssigned := .yes, suitableToObstructUse := .no } : Facts).mustNotObstruct.established false ∧
    ({ base with compensationEquitable := .yes } : Facts).compensationDue.established ∧
    ¬ ({ base with compensationEquitable := .unknown } : Facts).compensationDue.established ∧
    ¬ ({ base with compensationEquitable := .unknown } : Facts).compensationDue.established false := by decide

private def demo (id description : String) (f : Facts) : PackageCase :=
  ⟨"dwelling-" ++ id, description, f.findings, none, [],
    ["Eigentums-, Miet-, Belangs- und Billigkeitsfeststellungen sowie die Monatszahlen sind als Fallprämissen oder Eingaben vorgegeben."]⟩

def cases : List PackageCase := [
  demo "2-limit-joint" "Gemeinsames Eigentum oder gemeinsame Miete: Die Dauer ist zu befristen."
    { base with jointOwnershipOrTenancy := .yes },
  demo "2-six-months" "Recht des Täters oder eines Dritten: Befristung auf sechs Monate."
    { base with perpetratorOrThirdRightAloneOrJoint := .yes, firstPeriodMonths := 6 },
  demo "2-six-months-too-long" "Sieben Monate überschreiten die Grenze von sechs Monaten."
    { base with perpetratorOrThirdRightAloneOrJoint := .yes, firstPeriodMonths := 7 },
  demo "2-extension" "Kein anderer angemessener Wohnraum: Verlängerung um weitere sechs Monate."
    { base with couldNotObtainOtherAdequateHousing := .yes, overridingInterestsOpposeExtension := .no, firstPeriodMonths := 6, extensionMonths := 6 },
  demo "2-extension-too-long" "Sieben Monate Verlängerung überschreiten die Grenze von weiteren sechs Monaten."
    { base with couldNotObtainOtherAdequateHousing := .yes, overridingInterestsOpposeExtension := .no, firstPeriodMonths := 6, extensionMonths := 7 },
  demo "2-corresponding-rights" "Wohnungseigentum, Dauerwohnrecht oder dingliches Wohnrecht: Sätze 1 bis 3 gelten entsprechend."
    { base with correspondingRightTypePresent := .yes },
  demo "2-exclusion-no-further-injuries" "Weitere Verletzungen sind nicht zu besorgen und das Zusammenleben ist zumutbar."
    { base with furtherInjuriesNotFeared := .yes, cohabitationUnreasonableDueToSeverity := .no },
  demo "2-exclusion-severity-exception" "Wegen der Schwere der Tat ist das weitere Zusammenleben nicht zuzumuten."
    { base with furtherInjuriesNotFeared := .yes, cohabitationUnreasonableDueToSeverity := .yes },
  demo "2-exclusion-late-demand" "Das schriftliche Verlangen erfolgte erst nach vier Monaten."
    { base with monthsToWrittenDemand := 4, writtenDemandGiven := true },
  demo "2-exclusion-no-written-demand" "Ein schriftliches Verlangen liegt nicht vor."
    { base with monthsToWrittenDemand := 1, writtenDemandGiven := false },
  demo "2-timely-demand" "Das schriftliche Verlangen erfolgte innerhalb von drei Monaten."
    { base with monthsToWrittenDemand := 3, writtenDemandGiven := true },
  demo "2-exclusion-serious-interests" "Besonders schwerwiegende Belange des Täters stehen der Überlassung entgegen."
    { base with perpetratorVerySeriousInterestsOppose := .yes },
  demo "2-no-obstruct" "Die Wohnung ist zur Benutzung überlassen; eine Behinderung ist geeignet, die Nutzung zu vereiteln."
    { base with dwellingAssigned := .yes, suitableToObstructUse := .yes },
  demo "2-compensation" "Die Vergütung für die Nutzung entspricht der Billigkeit."
    { base with compensationEquitable := .yes },
  demo "2-compensation-open" "Ob eine Vergütung der Billigkeit entspricht, ist offen."
    { base with compensationEquitable := .unknown }
]

end Examples

def package : Package := ⟨"dwelling-limits", "Befristung und Verlängerung der Wohnungsüberlassung, Ausschlussgründe, Unterlassungspflicht und Vergütung nach § 2 Abs. 2 bis 5 GewSchG", Examples.cases⟩

end GermanLegalLean.GewSchG.DwellingLimits
