import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.BDSG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary BDSG.packages BDSG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json BDSG.packages BDSG.pinnedNormSet)
  | ["--package", id] =>
    match BDSG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] BDSG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte BDSG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe bdsg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe bdsg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
