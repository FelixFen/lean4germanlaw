import GermanLegalLean.Core

namespace GermanLegalLean.BGB.CaseEvidence

/-- Combine evidence only after matching records for the same question. -/
def merge : Evidence → Evidence → Evidence
  | .unknown, second => second
  | first, .unknown => first
  | first, second => if first == second then first else .disputed

end GermanLegalLean.BGB.CaseEvidence
