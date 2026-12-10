import GermanLegalLean.Statutes.Tax.Paragraphs

namespace GermanLegalLean.Tax

open Lean

private theorem all_supported (gs : List Guard) :
    (Guard.all gs).established = true ↔ ∀ g ∈ gs, g.established = true := by
  induction gs with
  | nil => simp [Guard.all, Guard.top, Guard.established]
  | cons g rest ih =>
    cases rest with
    | nil => simp [Guard.all]
    | cons h t =>
      change (g.established && (Guard.all (h :: t)).established) = true ↔ _
      rw [Bool.and_eq_true, ih]
      simp

private theorem all_refuted (gs : List Guard) :
    (Guard.all gs).established false = true ↔ ∃ g ∈ gs, g.established false = true := by
  induction gs with
  | nil => simp [Guard.all, Guard.top, Guard.established]
  | cons g rest ih =>
    cases rest with
    | nil => simp [Guard.all]
    | cons h t =>
      change (g.established false || (Guard.all (h :: t)).established false) = true ↔ _
      rw [Bool.or_eq_true, ih]
      simp

private theorem any_supported (gs : List Guard) :
    (Guard.any gs).established = true ↔ ∃ g ∈ gs, g.established = true := by
  induction gs with
  | nil => simp [Guard.any, Guard.bottom, Guard.established]
  | cons g rest ih =>
    cases rest with
    | nil => simp [Guard.any]
    | cons h t =>
      change (g.established || (Guard.any (h :: t)).established) = true ↔ _
      rw [Bool.or_eq_true, ih]
      simp

private theorem any_refuted (gs : List Guard) :
    (Guard.any gs).established false = true ↔ ∀ g ∈ gs, g.established false = true := by
  induction gs with
  | nil => simp [Guard.any, Guard.bottom, Guard.established]
  | cons g rest ih =>
    cases rest with
    | nil => simp [Guard.any]
    | cons h t =>
      change (g.established false && (Guard.any (h :: t)).established false) = true ↔ _
      rw [Bool.and_eq_true, ih]
      simp

/-- Mindestens eine Alternative hat für jedes ihrer Merkmale einen positiven Beleg. -/
theorem alternatives_supported_iff (groups : List (List Guard)) :
    (Guard.any (groups.map Guard.all)).established = true ↔
      ∃ group ∈ groups, ∀ g ∈ group, g.Holds true := by
  rw [any_supported]
  constructor
  · rintro ⟨_, hm, hs⟩
    obtain ⟨group, hg, rfl⟩ := List.mem_map.mp hm
    exact ⟨group, hg, fun g h => (Guard.established_iff g true).mp ((all_supported group).mp hs g h)⟩
  · rintro ⟨group, hg, hs⟩
    exact ⟨_, List.mem_map_of_mem hg, (all_supported group).mpr fun g h =>
      (Guard.established_iff g true).mpr (hs g h)⟩

/-- Jede Alternative hat mindestens ein durch einen negativen Beleg widerlegtes Merkmal. -/
theorem alternatives_refuted_iff (groups : List (List Guard)) :
    (Guard.any (groups.map Guard.all)).established false = true ↔
      ∀ group ∈ groups, ∃ g ∈ group, g.Holds false := by
  rw [any_refuted, List.forall_mem_map]
  simp only [all_refuted]
  simp only [Guard.established_iff]

/-- Der offene Fall verbindet das Fehlen eines vollständigen positiven Schlusses mit
    mindestens einer Alternative, deren Merkmale sämtlich ohne negativen Beleg sind. -/
theorem alternatives_open_iff (groups : List (List Guard)) :
    let guard := Guard.any (groups.map Guard.all)
    (guard.established = false ∧ guard.established false = false) ↔
      (∀ group ∈ groups, ¬ (∀ g ∈ group, g.Holds true)) ∧
      (∃ group ∈ groups, ∀ g ∈ group, ¬ g.Holds false) := by
  classical
  dsimp only
  simp only [Bool.eq_false_iff, ne_eq, alternatives_supported_iff, alternatives_refuted_iff]
  simp

private theorem map_group_checks (groups : List (List Condition)) (facts : Json) :
    (groups.mapM fun (cs : List Condition) => Guard.all <$> cs.mapM (fun c => c.guard facts)) =
      List.map Guard.all <$> (groups.mapM fun (cs : List Condition) => cs.mapM (fun c => c.guard facts)) := by
  induction groups with
  | nil => rfl
  | cons cs rest ih =>
    rw [List.mapM_cons, List.mapM_cons]
    cases headResult : cs.mapM (·.guard facts) with
    | error err => rfl
    | ok head =>
      simp [ih, headResult]

/-- Die produktive Regelauswertung bildet genau die durch die Merkmale belegten
    Konjunktionen und verknüpft diese disjunktiv. -/
theorem paragraph_guard_of_checked_groups (r : ParagraphRule) (facts : Json)
    (groups : List (List Guard))
    (h : (r.alternatives.mapM fun cs => cs.mapM (·.guard facts)) = .ok groups) :
    r.guard facts = .ok (Guard.any (groups.map Guard.all)) := by
  simp only [ParagraphRule.guard, bind_pure_comp, map_group_checks, h]
  rfl

/-- Alle zulässigen numerischen Operatoren verwenden die jeweilige natürliche
    Ordnungs- oder Gleichheitsrelation einschließlich ihrer Randfälle. -/
theorem numeric_comparison_iff (op : Comparison) (n k : Nat) :
    op.test n k = true ↔ match op with
      | .lt => n < k
      | .le => n ≤ k
      | .eq => n = k
      | .ge => n ≥ k
      | .gt => n > k := by
  cases op <;> simp [Comparison.test]

/-- Ein verneintes Tatsachenmerkmal wird durch einen negativen Beleg erfüllt
    und durch einen positiven Beleg widerlegt. -/
theorem negated_fact_evidence_iff (key : String) (e : Evidence) :
    ((Guard.neg (Guard.fact key e)).established = true ↔ e = .no) ∧
    ((Guard.neg (Guard.fact key e)).established false = true ↔ e = .yes) := by
  simp [Guard.established, Guard.fact]

private def assessStatus (conditions : String) (values : List (String × Json)) :
    Sum String String :=
  let result : Except String String := do
    let rule ← ParagraphRule.parse ("§ 1\tBeleg\t" ++ conditions ++ "\tFolge")
    let result ← rule.assess (Json.mkObj values)
    let status ← result.getObjVal? "status"
    status.getStr?
  match result with
  | .error e => .inl e
  | .ok value => .inr value

/- A allein genügt im Ausdruck A oder B und C. Eine nur teilweise belegte zweite
    Alternative kann offen bleiben oder durch ein einzelnes falsches Merkmal scheitern. -/
#guard
    let s := assessStatus "A || B && C"
    s [("A", true), ("C", false)] = .inr "supported" ∧
    s [("A", false), ("B", true), ("C", true)] = .inr "supported" ∧
    s [("A", false), ("C", false)] = .inr "refuted" ∧
    s [("A", false), ("B", true)] = .inr "open" ∧
    s [("A", Json.null), ("B", false)] = .inr "open"

#guard
    let s := assessStatus "!A"
    s [] = .inr "open" ∧
    s [("A", Json.null)] = .inr "open" ∧
    s [("A", false)] = .inr "supported" ∧
    s [("A", true)] = .inr "refuted" ∧
    s [("A", Json.str "false")] = .inl "A: Wahrheitswert erwartet"

#guard
    let s := assessStatus "!A && B"
    s [("A", false), ("B", true)] = .inr "supported" ∧
    s [("B", true)] = .inr "open" ∧
    s [("A", false)] = .inr "open" ∧
    s [("A", true)] = .inr "refuted" ∧
    s [("B", false)] = .inr "refuted"

private def atBoundary (op : String) : List (Sum String String) :=
  [3, 4, 5].map fun (n : Nat) => assessStatus ("X " ++ op ++ " 4") [("X", toJson n)]

#guard
    let yes : Sum String String := .inr "supported"
    let no : Sum String String := .inr "refuted"
    atBoundary "<" = [yes, no, no] ∧ atBoundary "<=" = [yes, yes, no] ∧
    atBoundary "=" = [no, yes, no] ∧ atBoundary ">=" = [no, yes, yes] ∧
    atBoundary ">" = [no, no, yes] ∧
    assessStatus "X >= 0" [("X", Json.null)] = .inr "open"

#guard
    assessStatus "A" [("A", toJson (1 : Nat))] = .inl "A: Wahrheitswert erwartet" ∧
    assessStatus "X > 0" [("X", true)] = .inl "X: nichtnegative ganze Zahl erwartet" ∧
    assessStatus "X > 0" [("X", toJson (-1 : Int))] =
      .inl "X: nichtnegative ganze Zahl erwartet" ∧
    assessStatus "X > 0" [("X", Json.str "4")] =
      .inl "X: nichtnegative ganze Zahl erwartet"

#guard
    let rule := assessStatus "Zufluss > 2024-02-29"
    rule [("Zufluss", "2024-03-01")] = .inr "supported" ∧
    rule [("Zufluss", "2024-02-29")] = .inr "refuted" ∧
    rule [("Zufluss", Json.null)] = .inr "open" ∧
    rule [("Zufluss", "2023-02-29")] = .inl "Zufluss: Kalenderdatum im Format JJJJ-MM-TT erwartet" ∧
    rule [("Zufluss", "2024-02-30")] = .inl "Zufluss: Kalenderdatum im Format JJJJ-MM-TT erwartet"

#print axioms GermanLegalLean.Tax.alternatives_supported_iff
#print axioms GermanLegalLean.Tax.alternatives_refuted_iff
#print axioms GermanLegalLean.Tax.alternatives_open_iff
#print axioms GermanLegalLean.Tax.numeric_comparison_iff
#print axioms GermanLegalLean.Tax.negated_fact_evidence_iff
#print axioms GermanLegalLean.Tax.paragraph_guard_of_checked_groups

end GermanLegalLean.Tax
