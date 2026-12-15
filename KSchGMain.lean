import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.KSchG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary KSchG.packages KSchG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json KSchG.packages KSchG.pinnedNormSet)
  | ["--package", id] =>
    match KSchG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] KSchG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte KSchG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe kschg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe kschg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
