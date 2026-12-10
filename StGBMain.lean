import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.StGB.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary StGB.packages StGB.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json StGB.packages StGB.pinnedNormSet)
  | ["--package", id] =>
    match StGB.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] StGB.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte StGB-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe stgb-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe stgb-demo [--json | --package PAKET-ID]"
    return 2
  return 0
