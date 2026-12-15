import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.InsO.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary InsO.packages InsO.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json InsO.packages InsO.pinnedNormSet)
  | ["--package", id] =>
    match InsO.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] InsO.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte InsO-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe inso-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe inso-demo [--json | --package PAKET-ID]"
    return 2
  return 0
