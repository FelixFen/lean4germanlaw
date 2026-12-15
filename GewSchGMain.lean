import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.GewSchG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary GewSchG.packages GewSchG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json GewSchG.packages GewSchG.pinnedNormSet)
  | ["--package", id] =>
    match GewSchG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] GewSchG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte GewSchG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe gewschg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe gewschg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
