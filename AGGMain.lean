import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.AGG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary AGG.packages AGG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json AGG.packages AGG.pinnedNormSet)
  | ["--package", id] =>
    match AGG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] AGG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte AGG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe agg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe agg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
