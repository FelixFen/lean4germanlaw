import GermanLegalLean.Examples.Cases

namespace GermanLegalLean

open BGB Examples

/-- 4 × 2 × 3 × 3 × 2. Die Spuren sind dieselben synthetischen
    Kaufverträge mit abgeschlossener Ereignisakte und ohne Ermächtigung. -/
def finiteCases : List LegalCase :=
  [6, 7, 17, 18].flatMap fun age =>
  [false, true].flatMap fun lasting =>
  [Evidence.yes, .no, .unknown].flatMap fun advantage =>
  [Evidence.yes, .no, .unknown].flatMap fun completion =>
  [10, 20].map fun horizon =>
    let test := withHorizon (fundsCase s!"S-{age}-{lasting}-{reprStr advantage}-{reprStr completion}-{horizon}"
      "Enumerierter Kaufvertrag mit einem §-110-Leistungsdatensatz." completion lawfulMeans) horizon
    let person := healthyAt age
    { test with
      person := if lasting then
        { person with pathologicalDisorder := .yes, freeChoiceExcluded := .yes }
        else person
      advantage := { solelyLegalAdvantage := advantage } }

def conflictFree (c : LegalCase) : Bool := c.assess.conflictPairs.isEmpty

def conflictRuleIds (evaluation : Evaluation) : List (String × String) :=
  evaluation.conflictPairs.map fun (a, b) => (a.rule.id, b.rule.id)

def priorityCycle : Evaluation :=
  let subject := Subject.contract "K"
  let rules := [
    mkRule "cycle-a" ["experiment.priority"] subject .capacityEffective .top,
    mkRule "cycle-b" ["experiment.priority"] subject .capacityIneffective .top,
    mkRule "cycle-independent" ["experiment.priority"] (.person "P") .adult .top
  ]
  let priorities := [
    ⟨"cycle-a", "cycle-b", "Fiktiver Vorrang A vor B", ["experiment.priority"]⟩,
    ⟨"cycle-b", "cycle-a", "Fiktiver Vorrang B vor A", ["experiment.priority"]⟩]
  evaluate ⟨"Vorrangzyklus", "experiment-vorrang", Profile.baseline.id, 10⟩ rules priorities

end GermanLegalLean
