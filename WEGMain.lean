import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.WEG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary WEG.packages WEG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json WEG.packages WEG.pinnedNormSet)
  | ["--package", id] =>
    match WEG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] WEG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte WEG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe weg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe weg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
