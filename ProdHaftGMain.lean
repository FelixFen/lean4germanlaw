import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.ProdHaftG.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary ProdHaftG.packages ProdHaftG.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json ProdHaftG.packages ProdHaftG.pinnedNormSet)
  | ["--package", id] =>
    match ProdHaftG.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] ProdHaftG.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte ProdHaftG-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe prodhaftg-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe prodhaftg-demo [--json | --package PAKET-ID]"
    return 2
  return 0
