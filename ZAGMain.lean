import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.ZAG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary ZAG.packages ZAG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json ZAG.packages ZAG.pinnedNormSet)
  | ["--package", id] =>
    match ZAG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] ZAG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte ZAG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe zag-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe zag-demo [--json | --package PAKET-ID]"
    return 2
  return 0
