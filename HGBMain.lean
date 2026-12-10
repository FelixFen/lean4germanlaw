import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.HGB.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary HGB.packages HGB.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json HGB.packages HGB.pinnedNormSet)
  | ["--package", id] =>
    match HGB.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] HGB.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte HGB-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe hgb-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe hgb-demo [--json | --package PAKET-ID]"
    return 2
  return 0
