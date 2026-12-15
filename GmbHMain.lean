import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.GmbHG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary GmbHG.packages GmbHG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json GmbHG.packages GmbHG.pinnedNormSet)
  | ["--package", id] =>
    match GmbHG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] GmbHG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte GmbHG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe gmbh-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe gmbh-demo [--json | --package PAKET-ID]"
    return 2
  return 0
