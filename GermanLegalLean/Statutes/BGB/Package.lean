import GermanLegalLean.Core

namespace GermanLegalLean.BGB

/-- Eine normbezogene Ableitungsalternative im sachlichen Ausschnitt eines Pakets.
    Der Typ der Rechtsfolge wird im jeweiligen Paket festgelegt. -/
structure Branch (α : Type) where
  id : String
  sources : List String
  subject : String
  outcome : α
  guard : Guard
  eventAt : Option Tick := none
  deriving Repr

def Branch.map (render : α → β) (branch : Branch α) : Branch β :=
  ⟨branch.id, branch.sources, branch.subject, render branch.outcome, branch.guard, branch.eventAt⟩

def Branch.supported (branch : Branch α) : Bool := branch.guard.established

theorem Branch.supported_iff (branch : Branch α) :
    branch.supported = true ↔ branch.guard.Holds true := Guard.established_iff _ _

def supportedBranches (branches : List (Branch α)) : List (Branch α) :=
  branches.filter Branch.supported

theorem mem_supportedBranches_iff (branches : List (Branch α)) (branch : Branch α) :
    branch ∈ supportedBranches branches ↔ branch ∈ branches ∧ branch.guard.Holds true := by
  simp [supportedBranches, Branch.supported_iff]

structure PackageCase where
  id : String
  description : String
  findings : List (Branch String)
  asOf : Option Tick := none
  premises : List Premise := []
  issues : List String := []
  deriving Repr

structure Package where
  id : String
  title : String
  cases : List PackageCase
  deriving Repr

end GermanLegalLean.BGB
