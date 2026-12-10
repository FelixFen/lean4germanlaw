import GermanLegalLean.Core
import Lean.Data.Json
import Std.Time.Format

namespace GermanLegalLean.Tax

open Lean

inductive Comparison where
  | lt | le | eq | ge | gt
  deriving Repr, DecidableEq

def Comparison.test : Comparison → Nat → Nat → Bool
  | .lt, n, limit => decide (n < limit)
  | .le, n, limit => decide (n ≤ limit)
  | .eq, n, limit => decide (n = limit)
  | .ge, n, limit => decide (n ≥ limit)
  | .gt, n, limit => decide (n > limit)

def Comparison.symbol : Comparison → String
  | .lt => "<" | .le => "<=" | .eq => "=" | .ge => ">=" | .gt => ">"

/-- The decimal key preserves chronological order for canonical Gregorian dates
    in the supported range 0001-01-01 to 9999-12-31. -/
private def dateKey (s : String) : Except String Nat := do
  let date ← Std.Time.PlainDate.fromSQLDateString s
  unless s.length == 10 && !s.startsWith "0000" && date.toSQLDateString == s do
    throw "Kalenderdatum im Format JJJJ-MM-TT erwartet"
  let some number := (s.replace "-" "").toNat? | throw "Ungültiges Kalenderdatum"
  return number

inductive Bound where
  | natural (limit : Nat)
  | date (iso : String) (key : Nat)
  deriving Repr

structure Condition where
  key : String
  comparison : Option (Comparison × Bound) := none
  negated : Bool := false
  deriving Repr

structure ParagraphRule where
  paragraph : String
  anchor : String
  sourceUnit : Option String := none
  sourcePath : List String := []
  conditions : String
  alternatives : List (List Condition)
  outcome : String
  deriving Repr

private def parseCondition (raw : String) : Except String Condition := do
  let negated := raw.startsWith "!"
  let s := if negated then raw.drop 1 else raw
  if s.isEmpty || s != s.trim || s.contains '!' then throw s!"Ungültiges Tatbestandsmerkmal: {raw}"
  for (token, op) in [(" <= ", Comparison.le), (" >= ", .ge), (" < ", .lt),
      (" > ", .gt), (" = ", .eq)] do
    match s.splitOn token with
    | [key, value] =>
      let limit ← match value.toNat? with
        | some n => pure (Bound.natural n)
        | none => Bound.date value <$> (dateKey value).mapError (fun _ => s!"Ungültiger Grenzwert in {s}")
      if key.trim.isEmpty then throw s!"Fehlende Bezeichnung in {s}"
      return ⟨key, some (op, limit), negated⟩
    | [_] => pure ()
    | _ => throw s!"Mehrdeutiger Vergleich in {s}"
  return ⟨s, none, negated⟩

def ParagraphRule.parse (line : String) : Except String ParagraphRule := do
  let [paragraph, source, conditions, outcome] := line.splitOn "\t"
    | throw "Eine Regel benötigt vier TSV-Felder."
  let (sourceUnit, sourcePath, anchor) ← match source.splitOn " | " with
    | [anchor] => pure (none, [], anchor)
    | [location, anchor] => do
      let unit :: path := location.splitOn " / " | throw "Leere Fundstelle"
      unless (unit.startsWith "Abs. " || unit == "unnummeriert") && path.all (!·.isEmpty) do
        throw s!"Ungültige Absatzangabe: {location}"
      pure (some unit, path, anchor)
    | _ => throw s!"Mehrdeutige Fundstelle: {source}"
  unless paragraph.startsWith "§ " && !anchor.trim.isEmpty && !outcome.trim.isEmpty do
    throw s!"Unvollständige Regel für {paragraph}"
  let alternatives ← (conditions.splitOn " || ").mapM fun alternative =>
    (alternative.splitOn " && ").mapM parseCondition
  return {paragraph, anchor, sourceUnit, sourcePath, conditions, alternatives, outcome}

/-- Eine fehlende oder unbekannte Feststellung wird als offene Prämisse an den
    gemeinsamen Guard-Auswerter übergeben. Vergleichsoperanden sind natürliche
    Zahlen in der im Schlüssel genannten Einheit oder ISO-Kalenderdaten. -/
private def Condition.atom (c : Condition) (facts : Json) : Except String Guard := do
  let value := (facts.getObjVal? c.key).toOption.getD .null
  match c.comparison with
  | none =>
    if value == .null then return .fact c.key .unknown
    let b ← value.getBool?.mapError fun _ => s!"{c.key}: Wahrheitswert erwartet"
    return .fact c.key (if b then .yes else .no)
  | some (op, .natural limit) =>
    let label := s!"{c.key} {op.symbol} {limit}"
    if value == .null then return .fact label .unknown
    let n ← value.getNat?.mapError fun _ => s!"{c.key}: nichtnegative ganze Zahl erwartet"
    return .check label (op.test n limit)
  | some (op, .date iso limit) =>
    let label := s!"{c.key} {op.symbol} {iso}"
    if value == .null then return .fact label .unknown
    let n ← (value.getStr? >>= dateKey).mapError fun _ => s!"{c.key}: Kalenderdatum im Format JJJJ-MM-TT erwartet"
    return .check label (op.test n limit)

/-- Die Verneinung bezieht sich auf dasselbe Eingabefeld wie die positive
    Bedingung. Ein unbekannter Wert bleibt auch unter Verneinung offen. -/
def Condition.guard (c : Condition) (facts : Json) : Except String Guard := do
  let g ← c.atom facts
  return if c.negated then .neg g else g

def ParagraphRule.guard (r : ParagraphRule) (facts : Json) : Except String Guard := do
  let groups ← r.alternatives.mapM fun group => do
    return Guard.all (← group.mapM (·.guard facts))
  return Guard.any groups

def ParagraphRule.keys (r : ParagraphRule) : List String :=
  (r.alternatives.flatMap (fun group => group.map (·.key))).eraseDups

def ParagraphRule.describe (r : ParagraphRule) : List (String × Json) :=
  [("anchor", toJson r.anchor), ("conditions", toJson r.conditions),
   ("inputs", toJson r.keys), ("outcome", toJson r.outcome)] ++
  (r.sourceUnit.toList.map fun unit => ("sourceUnit", toJson unit)) ++
  (if r.sourcePath.isEmpty then [] else [("sourcePath", toJson r.sourcePath)])

private def witnessesJson (ps : List Premise) : Json :=
  toJson (ps.eraseDups.map fun p =>
    Json.mkObj [("condition", toJson p.label), ("value", toJson (p.evidence == .yes))])

def ParagraphRule.assess (r : ParagraphRule) (facts : Json) : Except String Json := do
  let g ← r.guard facts
  let status := if g.established then "supported" else if g.established false then "refuted" else "open"
  return Json.mkObj (r.describe ++ [("status", toJson status), ("supportedBy", witnessesJson g.witnesses),
    ("refutedBy", witnessesJson (g.witnesses false)), ("missing", toJson (g.gaps.map (·.label)).eraseDups)])

structure Paragraph where
  name : String
  status : String
  rules : List ParagraphRule

def Paragraph.assess (p : Paragraph) (facts : Json) : Except String Json := do
  let supplied ← facts.getObj?
  let allowed := p.rules.flatMap ParagraphRule.keys
  for key in supplied.fold (fun keys key _ => key :: keys) [] do
    unless allowed.contains key do throw s!"{p.name}: unbekanntes Eingabefeld {key}"
  let results ← p.rules.mapM (·.assess facts)
  return Json.mkObj [("paragraph", toJson p.name), ("sourceStatus", toJson p.status),
    ("rules", toJson results)]

private def rows (content header : String) : Except String (List String) := do
  let lines := ((content.replace "\r\n" "\n").splitOn "\n").filter (!·.isEmpty)
  if lines.head? != some header then throw s!"Tabellenkopf fehlt: {header}"
  return lines.drop 1

private def sortKey (p : Paragraph) : Nat × String :=
  let chars := (p.name.drop 2).toList
  let digits := chars.takeWhile Char.isDigit
  ((String.mk digits).toNat?.getD 0, String.mk (chars.drop digits.length))

/-- Lädt den geprüften Katalog eines Gesetzes. Die Reihenfolge der Zweige
    eines Paragraphen entspricht der Quellenakte. -/
def parseParagraphs (law : String) (tables : List String) (inactive : String) :
    Except String (List Paragraph) := do
  let mut byNumber : Std.HashMap String (List ParagraphRule) := {}
  for table in tables do
    for line in ← rows table "paragraph\tanchor\tconditions\toutcome" do
      let r ← ParagraphRule.parse line
      byNumber := byNumber.insert r.paragraph (r :: byNumber.getD r.paragraph [])
  let mut entries := byNumber.toList.map fun (name, rules) =>
    Paragraph.mk name "Regeltext" rules.reverse
  for line in ← rows inactive "law\tparagraph\tstatus" do
    let [id, name, status] := line.splitOn "\t" | throw "Ungültiger Statusvermerk"
    if id == law then entries := ⟨name, status, []⟩ :: entries
  return entries.mergeSort fun a b =>
    let (n, suffixA) := sortKey a
    let (m, suffixB) := sortKey b
    n < m || (n == m && suffixA ≤ suffixB)

end GermanLegalLean.Tax
