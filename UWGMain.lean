import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.UWG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary UWG.packages UWG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json UWG.packages UWG.pinnedNormSet)
  | ["--package", id] =>
    match UWG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] UWG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte UWG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe uwg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe uwg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
