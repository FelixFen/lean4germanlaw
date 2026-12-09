import GermanLegalLean.Core

namespace GermanLegalLean

structure Priority where
  winner : String
  loser : String
  reason : String
  sources : List String
  deriving Repr

structure Candidate where
  index : Nat
  rule : Rule
  deriving Repr

structure Attack where
  attacker : Nat
  target : Nat
  priority : Priority
  deriving Repr

def Candidate.linksTo (a b : Candidate) (priority : Priority) : Bool :=
  a.rule.id == priority.winner && b.rule.id == priority.loser &&
    a.rule.sameScope b.rule && a.rule.outcome.incompatible b.rule.outcome

def attackGraph (candidates : List Candidate) (priorities : List Priority) : List Attack :=
  candidates.flatMap fun a =>
    candidates.flatMap fun b =>
      (priorities.filter (a.linksTo b)).map fun priority => ⟨a.index, b.index, priority⟩

def attackers (graph : List Attack) (target : Nat) : List Nat :=
  (graph.filter fun attack => attack.target == target).map Attack.attacker

/-- Durch Gründe endlicher Tiefe gestützte Vorrangentscheidung.
    Rang null enthält weder Entscheidungen noch Verdrängungen. -/
def Grounded (graph : List Attack) : Nat → Nat → Bool → Prop
  | 0, _, _ => False
  | depth + 1, index, true =>
    ∀ attacker ∈ attackers graph index, Grounded graph depth attacker false
  | depth + 1, index, false =>
    ∃ attacker ∈ attackers graph index, Grounded graph depth attacker true

def grounded (graph : List Attack) : Nat → Nat → Bool → Bool
  | 0, _, _ => false
  | depth + 1, index, true =>
    (attackers graph index).all fun attacker => grounded graph depth attacker false
  | depth + 1, index, false =>
    (attackers graph index).any fun attacker => grounded graph depth attacker true

theorem grounded_iff (graph : List Attack) (depth index : Nat) (positive : Bool) :
    grounded graph depth index positive = true ↔ Grounded graph depth index positive := by
  induction depth generalizing index positive with
  | zero => simp [grounded, Grounded]
  | succ depth ih =>
    cases positive <;> simp [grounded, Grounded, List.all_eq_true, List.any_eq_true, ih]

theorem grounded_exclusive (graph : List Attack) (depth index : Nat) :
    Grounded graph depth index true → Grounded graph depth index false → False := by
  induction depth generalizing index with
  | zero => simp [Grounded]
  | succ depth ih =>
    intro positive negative
    obtain ⟨attacker, membership, proof⟩ := negative
    exact ih attacker proof (positive attacker membership)

structure Evaluation where
  context : Context
  rules : List Rule
  candidates : List Candidate
  graph : List Attack
  depth : Nat
  deriving Repr

def evaluate (context : Context) (rules : List Rule) (priorities : List Priority) : Evaluation :=
  let candidates := (supported context.asOf rules).zipIdx.map fun (rule, index) => ⟨index, rule⟩
  ⟨context, rules, candidates, attackGraph candidates priorities, candidates.length + 1⟩

theorem candidate_supported (context : Context) (rules : List Rule) (priorities : List Priority)
    (candidate : Candidate) (membership : candidate ∈ (evaluate context rules priorities).candidates) :
    candidate.rule ∈ rules ∧ (candidate.rule.guardAt context.asOf).Holds true := by
  obtain ⟨⟨rule, index⟩, indexed, rfl⟩ := List.mem_map.mp membership
  exact (mem_supported_iff context.asOf rules rule).mp (List.fst_mem_of_mem_zipIdx (x := (rule, index)) indexed)

theorem candidate_exists_iff (context : Context) (rules : List Rule) (priorities : List Priority)
    (rule : Rule) :
    (∃ candidate ∈ (evaluate context rules priorities).candidates, candidate.rule = rule) ↔
      rule ∈ rules ∧ (rule.guardAt context.asOf).Holds true := by
  constructor
  · rintro ⟨candidate, membership, rfl⟩
    exact candidate_supported context rules priorities candidate membership
  · intro support
    have indexed : rule ∈ ((supported context.asOf rules).zipIdx.map Prod.fst) := by
      rwa [List.zipIdx_map_fst, mem_supported_iff]
    obtain ⟨⟨_, index⟩, membership, rfl⟩ := List.mem_map.mp indexed
    exact ⟨⟨index, _⟩, List.mem_map.mpr ⟨(_, index), membership, rfl⟩, rfl⟩

def Evaluation.isEffective (evaluation : Evaluation) (candidate : Candidate) : Bool :=
  grounded evaluation.graph evaluation.depth candidate.index true

def Evaluation.isDisplaced (evaluation : Evaluation) (candidate : Candidate) : Bool :=
  grounded evaluation.graph evaluation.depth candidate.index false

def Evaluation.effective (evaluation : Evaluation) : List Candidate :=
  evaluation.candidates.filter evaluation.isEffective

def Evaluation.displaced (evaluation : Evaluation) : List Candidate :=
  evaluation.candidates.filter evaluation.isDisplaced

def Evaluation.unresolved (evaluation : Evaluation) : List Candidate :=
  evaluation.candidates.filter fun c => !evaluation.isEffective c && !evaluation.isDisplaced c

theorem effective_iff (evaluation : Evaluation) (candidate : Candidate) :
    candidate ∈ evaluation.effective ↔
      candidate ∈ evaluation.candidates ∧
      Grounded evaluation.graph evaluation.depth candidate.index true := by
  simp [Evaluation.effective, Evaluation.isEffective, grounded_iff]

theorem displaced_iff (evaluation : Evaluation) (candidate : Candidate) :
    candidate ∈ evaluation.displaced ↔
      candidate ∈ evaluation.candidates ∧
      Grounded evaluation.graph evaluation.depth candidate.index false := by
  simp [Evaluation.displaced, Evaluation.isDisplaced, grounded_iff]

def Evaluation.isOpenRule (evaluation : Evaluation) (rule : Rule) : Bool :=
  let guard := rule.guardAt evaluation.context.asOf
  !guard.established && !guard.established false

def Evaluation.conflictPairs (evaluation : Evaluation) : List (Candidate × Candidate) :=
  evaluation.effective.flatMap fun a =>
    (evaluation.effective.filter fun b =>
      a.index < b.index && a.rule.sameScope b.rule && a.rule.outcome.incompatible b.rule.outcome
    ).map fun b => (a, b)

def Collides (a b : Candidate) : Prop :=
  a.index < b.index ∧ a.rule.subject = b.rule.subject ∧
    a.rule.outcome.question = b.rule.outcome.question ∧
    a.rule.outcome.incompatible b.rule.outcome = true

theorem conflict_iff (evaluation : Evaluation) (a b : Candidate) :
    (a, b) ∈ evaluation.conflictPairs ↔
      a ∈ evaluation.effective ∧ b ∈ evaluation.effective ∧ Collides a b := by
  simp only [Evaluation.conflictPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Prod.mk.injEq, Collides, Rule.sameScope]
  constructor
  · rintro ⟨_, left, _, ⟨right, ⟨⟨ordered, subjects, questions⟩, incompatible⟩⟩, rfl, rfl⟩
    exact ⟨left, right, ordered, subjects, questions, incompatible⟩
  · rintro ⟨left, right, ordered, subjects, questions, incompatible⟩
    exact ⟨a, left, b, ⟨right, ⟨⟨ordered, subjects, questions⟩, incompatible⟩⟩, rfl, rfl⟩

theorem conflict_has_two_grounded_supports (context : Context) (rules : List Rule)
    (priorities : List Priority) (left right : Candidate)
    (witness : (left, right) ∈ (evaluate context rules priorities).conflictPairs) :
    let run := evaluate context rules priorities
    Collides left right ∧
      (left.rule ∈ rules ∧ (left.rule.guardAt context.asOf).Holds true ∧
        Grounded run.graph run.depth left.index true) ∧
      (right.rule ∈ rules ∧ (right.rule.guardAt context.asOf).Holds true ∧
        Grounded run.graph run.depth right.index true) := by
  obtain ⟨hl, hr, clash⟩ := (conflict_iff _ left right).mp witness
  obtain ⟨ml, gl⟩ := (effective_iff _ left).mp hl
  obtain ⟨mr, gr⟩ := (effective_iff _ right).mp hr
  obtain ⟨rl, pl⟩ := candidate_supported context rules priorities left ml
  obtain ⟨rr, pr⟩ := candidate_supported context rules priorities right mr
  exact ⟨clash, ⟨rl, pl, gl⟩, ⟨rr, pr, gr⟩⟩

/-- Endliche Wegsuche im Graphen der gestützten Kandidaten. Ein
    einfacher Zyklus hat maximal so viele Kanten wie der Graph Knoten. -/
def returnsTo (graph : List Attack) (target : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | depth + 1, current =>
    (attackers graph current).any fun next => next == target || returnsTo graph target depth next

def Evaluation.cyclic (evaluation : Evaluation) : List Candidate :=
  evaluation.candidates.filter fun candidate =>
    returnsTo evaluation.graph candidate.index evaluation.candidates.length candidate.index

end GermanLegalLean
