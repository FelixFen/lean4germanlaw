import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.DSGVO.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary DSGVO.packages DSGVO.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json DSGVO.packages DSGVO.pinnedNormSet)
  | ["--package", id] =>
    match DSGVO.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] DSGVO.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte DSGVO-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe dsgvo-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe dsgvo-demo [--json | --package PAKET-ID]"
    return 2
  return 0
