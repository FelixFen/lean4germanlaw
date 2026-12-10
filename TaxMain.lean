import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.EStG.Package
import GermanLegalLean.Statutes.AO.Package
import GermanLegalLean.Statutes.UStG.Package

open GermanLegalLean Report.Json

/-- Die Kennungen bezeichnen die XML-Builds in sources/tax/manifest.json. -/
private def editions : List (BGB.Package × String) :=
  [(EStG.package, "20261209215506"), (AO.package, "20261123220005"),
   (UStG.package, "20261123220014")]

private def render (selected : List (BGB.Package × String)) : String :=
  obj [("schemaVersion", num 1),
    ("sourceBuilds", obj (editions.map fun (p, date) => (p.id, str date))),
    ("packages", arrayOf (fun (p, _) => PackageReport.packageJson p) selected)]

private def usage := "Verwendung: lake exe tax-demo [--json | --package estg|ao|ustg]"

def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    for (p, _) in editions do
      IO.println s!"{p.id} · {p.title} · {p.cases.length} Fälle"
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
