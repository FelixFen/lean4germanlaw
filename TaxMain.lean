import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.EStG.Package
import GermanLegalLean.Statutes.AO.Package
import GermanLegalLean.Statutes.UStG.Package
import TaxCatalog
import GermanLegalLean.Statutes.EStG.Tariff

open GermanLegalLean Report.Json

/-- Die Kennungen bezeichnen die XML-Builds in sources/tax/manifest.json. -/
private def editions : List (BGB.Package × String) :=
  [(EStG.package, "20261209215506"), (AO.package, "20261123220005"),
   (UStG.package, "20261123220014")]

private def render (selected : List (BGB.Package × String)) : String :=
  obj [("schemaVersion", num 1),
    ("sourceBuilds", obj (editions.map fun (p, date) => (p.id, str date))),
    ("packages", arrayOf (fun (p, _) => PackageReport.packageJson p) selected)]

private def usage := String.intercalate "\n" [
  "lake exe tax-demo [--json | --package GESETZ]",
  "lake exe tax-demo --paragraphs GESETZ",
  "lake exe tax-demo --paragraph GESETZ NUMMER [--facts DATEI.json]",
  "lake exe tax-demo --cases GESETZ DATEI.json",
  "lake exe tax-demo --tarif-2026 grund|splitting ZU_VERSTEUERNDES_EINKOMMEN_IN_CENT",
  "GESETZ: estg, ao oder ustg. Als DATEI ist auch - für die Standardeingabe möglich."]

/-- In einem gültigen JSON-Text ist jeder Doppelpunkt außerhalb von Strings
    ein Objektfeld. Doppelte Schlüssel verschwinden beim Aufbau des Json-Baums.
    Der Vergleich erfasst auch verschachtelte und unterschiedlich escapte Schlüssel. -/
private def fieldCount (s : String) : Nat := Id.run do
  let mut count := 0
  let mut quoted := false
  let mut escaped := false
  for c in s.toList do
    if escaped then escaped := false
    else if quoted && c == '\\' then escaped := true
    else if c == '"' then quoted := !quoted
    else if !quoted && c == ':' then count := count + 1
  return count

private def readJson (path : String) : IO Lean.Json := do
  let content ← if path == "-" then do
    let stream ← IO.getStdin
    let mut buffer := ""
    repeat
      let line ← stream.getLine
      if line.isEmpty then break
      buffer := buffer ++ line
    pure buffer
  else IO.FS.readFile path
  let json ← IO.ofExcept (Lean.Json.parse content)
  unless fieldCount content == fieldCount json.compress do
    throw (IO.userError "Doppelter JSON-Schlüssel in der Falleingabe.")
  return json

private def paragraphResult (entries : List Tax.Paragraph) (number : String) (facts : Lean.Json) :
    Except String Lean.Json := do
  let name := if number.startsWith "§ " then number else "§ " ++ number
  let some p := entries.find? (·.name == name) | throw s!"Unbekannter Paragraph: {name}"
  p.assess facts

private def catalogCommand (law : String) (args : List String) : IO UInt32 := do
  try
    let entries ← IO.ofExcept (Tax.catalog law)
    let some (_, build) := editions.find? (fun (p, _) => p.id == law)
      | throw (IO.userError s!"Unbekannte Fassung: {law}")
    let data ← match args with
      | [] => pure <| Lean.toJson (entries.map fun p => Lean.Json.mkObj [
          ("paragraph", Lean.toJson p.name), ("sourceStatus", Lean.toJson p.status),
          ("rules", Lean.toJson (p.rules.map fun r => Lean.Json.mkObj r.describe))])
      | ["--cases", file] => do
        let inputs ← IO.ofExcept (← readJson file).getArr?
        let results ← IO.ofExcept <| inputs.mapM fun input => do
          for key in (← input.getObj?).fold (fun keys key _ => key :: keys) [] do
            unless ["paragraph", "facts", "law", "sourceBuild"].contains key do
              throw s!"Unbekanntes Fallfeld: {key}"
          for (key, value) in [("law", law), ("sourceBuild", build)] do
            if let .ok actual := input.getObjVal? key then
              unless actual == Lean.toJson value do throw s!"{key}: erwartet {value}"
          let number ← (← input.getObjVal? "paragraph").getStr?
          paragraphResult entries number (← input.getObjVal? "facts")
        pure (Lean.toJson results)
      | [number] => IO.ofExcept (paragraphResult entries number (Lean.Json.mkObj []))
      | [number, "--facts", file] =>
        IO.ofExcept (paragraphResult entries number (← readJson file))
      | _ => throw (IO.userError usage)
    let report := Lean.Json.mkObj [
      ("schemaVersion", 1), ("scope", "individual-rule-branches"),
      ("law", Lean.toJson law), ("sourceBuild", Lean.toJson build), ("result", data)]
    IO.println report.compress
    return (0 : UInt32)
  catch e =>
    IO.eprintln (toString e)
    return (2 : UInt32)

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for (p, _) in editions do
      IO.println s!"{p.id} · {p.title} · {p.cases.length} Fälle"
    IO.println "Alle Paragraphen: lake exe tax-demo --paragraphs GESETZ"
  | ["--paragraphs", law] => return ← catalogCommand law []
  | ["--cases", law, file] => return ← catalogCommand law ["--cases", file]
  | "--paragraph" :: law :: number :: rest => return ← catalogCommand law (number :: rest)
  | ["--tarif-2026", mode, cents] =>
    let some input := cents.toInt? | IO.eprintln usage; return 2
    let tax ← match mode with
      | "grund" => pure (EStG.tariff2026 input)
      | "splitting" => pure (EStG.splittingTariff2026 input)
      | _ => IO.eprintln usage; return 2
    IO.println (Lean.Json.mkObj [("tarif", Lean.toJson mode), ("veranlagungszeitraum", 2026),
      ("einkommenCent", Lean.toJson input), ("tariflicheEinkommensteuerEuro", Lean.toJson tax)]).compress
  | ["--json"] => IO.println (render editions)
  | ["--package", id] =>
    match editions.find? (fun (p, _) => p.id == id) with
    | some entry => IO.println (render [entry])
    | none =>
      IO.eprintln ("Unbekanntes Steuerpaket: " ++ id)
      return 2
  | ["--help"] => IO.println usage
  | _ =>
    IO.eprintln usage
    return 2
  return 0
