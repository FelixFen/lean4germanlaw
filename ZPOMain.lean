import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.ZPO.Packages

open GermanLegalLean

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.println (PackageReport.summary ZPO.packages ZPO.pinnedNormSet)
  | ["--json"] => IO.println (PackageReport.json ZPO.packages ZPO.pinnedNormSet)
  | ["--package", id] =>
    match ZPO.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package] ZPO.pinnedNormSet)
    | none =>
      IO.eprintln s!"Unbekannte ZPO-Paketkennung: {id}"
      return 2
  | ["--help"] => IO.println "Verwendung: lake exe zpo-demo [--json | --package PAKET-ID]"
  | _ =>
    IO.eprintln "Verwendung: lake exe zpo-demo [--json | --package PAKET-ID]"
    return 2
  return 0
