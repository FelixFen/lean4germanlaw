import Std

namespace GermanLegalLean.BGB.Inventory

/-!
Prüft die Paragraphennummerierung einer GiI-Inventur. Ein Einzelschlüssel hat
einen positiven dezimalen Stamm ohne führende Null und optional ein Suffix
aus ASCII-Kleinbuchstaben.

Ein Sammelwegfall beginnt mit `(XXXX)` und `§§`, wahlweise mit ASCII-Leerzeichen
dazwischen. Auf `§§` folgen zwei Schlüssel, verbunden durch `bis`, `und` oder
`u.` und durch ASCII-Leerzeichen getrennt. Bei `bis` stehen entweder zwei
aufsteigende unsuffigierte Schlüssel oder zwei aufsteigende, einbuchstabige
Suffixe mit demselben Stamm. Bei `und` und `u.` zählen genau die beiden genannten
Schlüssel. Mehrbuchstabige Endpunkte von Sammelangaben erfordern eine gesonderte
Prüfung und werden von dieser Grammatik abgelehnt.
-/

private structure ParagraphKey where
  stem : Nat
  suffix : List Char

private def ParagraphKey.render (key : ParagraphKey) : String :=
  toString key.stem ++ String.mk key.suffix

private def parseKey (input : List Char) : Except String ParagraphKey := do
  let (digits, suffix) := input.span Char.isDigit
  let invalid := s!"Ungültiger Paragraphenschlüssel {String.mk input}"
  match digits with
  | [] | '0' :: _ => throw invalid
  | _ =>
    unless suffix.all Char.isLower do
      throw invalid
    let stem := digits.foldl (fun value digit => value * 10 + (digit.toNat - '0'.toNat)) 0
    return ⟨stem, suffix⟩

private inductive GroupRelation where
  | interval
  | pair

private structure GroupSpec where
  relation : GroupRelation
  first : ParagraphKey
  last : ParagraphKey

private def words (chars : List Char) : List (List Char) :=
  let groups := chars.foldr (fun char groups =>
    match groups with
    | [] => [[char]]
    | word :: rest =>
      if char == ' ' then [] :: word :: rest else (char :: word) :: rest) [[]]
  groups.filter (!·.isEmpty)

private def parseGroup (label : String) : Except String GroupSpec := do
  let invalid := s!"Unbekannte Form des Sammelwegfalls {label}"
  let '(' :: 'X' :: 'X' :: 'X' :: 'X' :: ')' :: rest := label.toList
    | throw invalid
  let [['§', '§'], firstText, relationText, lastText] := words rest
    | throw invalid
  let relation ← match relationText with
    | ['b', 'i', 's'] => pure GroupRelation.interval
    | ['u', 'n', 'd'] | ['u', '.'] => pure GroupRelation.pair
    | _ => throw invalid
  let first ← parseKey firstText
  let last ← parseKey lastText
  if first.suffix.length > 1 || last.suffix.length > 1 then
    throw s!"Mehrbuchstabiger Endpunkt im Sammelwegfall {label}"
  return ⟨relation, first, last⟩

private def numericInterval (first last : Nat) : List Nat :=
  (List.range (last - first + 1)).map (first + ·)

/-- Die im Prüfer verwendete Intervallaufzählung umfasst bei geordneten
    Grenzen genau die natürlichen Zahlen zwischen beiden Grenzen. -/
theorem memNumericInterval (first last value : Nat) (ordered : first ≤ last) :
    value ∈ (List.range (last - first + 1)).map (first + ·) ↔
      first ≤ value ∧ value ≤ last := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · intro ⟨index, inRange, valueEq⟩
    omega
  · intro ⟨lower, upper⟩
    exact ⟨value - first, by omega, by omega⟩

private def expandGroup (label : String) (limit : Nat) : Except String (List ParagraphKey) := do
  let group ← parseGroup label
  if group.first.stem > limit || group.last.stem > limit then
    throw s!"Endpunkt jenseits von § {limit} im Sammelwegfall {label}"
  let invalid := s!"Unbekanntes oder nicht aufsteigendes Intervall im Sammelwegfall {label}"
  match group.relation, group.first.suffix, group.last.suffix with
  | .pair, _, _ => return [group.first, group.last]
  | .interval, [], [] =>
    unless group.first.stem < group.last.stem do
      throw invalid
    return (numericInterval group.first.stem group.last.stem).map (fun stem => ⟨stem, []⟩)
  | .interval, [first], [last] =>
    unless group.first.stem == group.last.stem && first < last do
      throw invalid
    return (numericInterval first.toNat last.toNat).map
      (fun code => ⟨group.first.stem, [Char.ofNat code]⟩)
  | .interval, _, _ => throw invalid

private def addKey (seen : Std.TreeSet String) (limit : Nat) (key : ParagraphKey) :
    Except String (Std.TreeSet String) := do
  let rendered := key.render
  if key.stem > limit then
    throw s!"Paragraphenschlüssel {rendered} jenseits von § {limit}"
  if seen.contains rendered then
    throw s!"Doppelter Paragraphenschlüssel {rendered}"
  return seen.insert rendered

/-- Meldet Nummernlücken und Mehrfachbelegungen. Bei Erfolg ist das Ergebnis
    die Anzahl der einzelnen Schlüssel, die aus den Sammelwegfällen folgen. -/
def checkNumbering (individual : Array String) (groupLabels : Array String) (last : Nat) :
    Except String Nat := do
  let mut seen : Std.TreeSet String := {}
  for input in individual do
    let key ← parseKey input.toList
    seen ← addKey seen last key
  let mut expanded := 0
  for label in groupLabels do
    let keys ← expandGroup label last
    for key in keys do
      seen ← addKey seen last key
      expanded := expanded + 1
  for index in List.range last do
    let stem := toString (index + 1)
    unless seen.contains stem do
      throw s!"Fehlender Paragraphenschlüssel {stem}"
  return expanded

/-- Gibt die einzelnen kanonischen Paragraphenschlüssel eines Sammelwegfalls
    aus. Die Syntax und die obere Grenze entsprechen `checkNumbering`. -/
def expandGroupKeys (label : String) (limit : Nat) : Except String (List String) := do
  let keys ← expandGroup label limit
  return keys.map ParagraphKey.render

private def successCount (result : Except String Nat) : Option Nat :=
  match result with
  | .ok count => some count
  | .error _ => none

theorem numericRangeExpanded : expandGroupKeys "(XXXX)§§ 2354 bis 2359" 2385 =
    .ok ["2354", "2355", "2356", "2357", "2358", "2359"] := by rfl

theorem letterRangeExpanded : expandGroupKeys "(XXXX) §§ 1615b bis 1615k" 2385 =
    .ok ["1615b", "1615c", "1615d", "1615e", "1615f", "1615g", "1615h", "1615i", "1615j", "1615k"] :=
  by rfl

example : expandGroupKeys "(XXXX) §§ 2258a und 2258b" 2385 = .ok ["2258a", "2258b"] := by rfl

example : expandGroupKeys "(XXXX) §§ 514 u. 515" 2385 = .ok ["514", "515"] := by rfl

example : successCount (checkNumbering #["1", "1aa", "4"] #["(XXXX)§§ 2 und 3"] 4) =
    some 2 := by decide

theorem numberingGapRejected : checkNumbering #["1", "2a", "3"] #[] 3 =
    .error "Fehlender Paragraphenschlüssel 2" := by rfl

example : successCount (checkNumbering #["1", "1"] #[] 1) = none := by decide

theorem numberingOverlapRejected : checkNumbering #["1", "2"] #["(XXXX) §§ 2 bis 3"] 3 =
    .error "Doppelter Paragraphenschlüssel 2" := by rfl

example : successCount (checkNumbering #["1"]
    #["(XXXX) §§ 2 bis 3", "(XXXX) §§ 3 und 4"] 4) = none := by decide

example : successCount (checkNumbering #["1", "2a"] #[] 1) = none := by decide

example : successCount (checkNumbering #["1"] #["(XXXX) §§ 2 bis 3"] 2) = none := by decide

example : expandGroupKeys "(XXXX) §§ 1a bis 2a" 2 =
    .error "Unbekanntes oder nicht aufsteigendes Intervall im Sammelwegfall (XXXX) §§ 1a bis 2a" :=
  by rfl

example : expandGroupKeys "(XXXX) §§ 1a bis 1ba" 1 =
    .error "Mehrbuchstabiger Endpunkt im Sammelwegfall (XXXX) §§ 1a bis 1ba" := by rfl

end GermanLegalLean.BGB.Inventory
