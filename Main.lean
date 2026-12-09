import GermanLegalLean.Analysis.Report
import GermanLegalLean.Analysis.PackageReport
import GermanLegalLean.Statutes.BGB.Inventory
import GermanLegalLean.Statutes.BGB.InventoryRanges
import GermanLegalLean.Statutes.BGB.Packages

open GermanLegalLean Examples Report

private def usage : String :=
  "Verwendung: lake exe legal-demo [--json | --case FALL-ID [--json] | --bgb INVENTAR.tsv | --packages [--json] | --package PAKET-ID]"

private def checkBgbInventory (path : String) : IO UInt32 := do
  let data ← IO.FS.readFile path
  -- Das letzte Stammkennzeichen der gepinnten BGB-Fassung.
  let lastNumber := 2385
  let result : Except String String := do
    let inventory ← BGB.Inventory.checkText pinnedNormSet data
    let (individual, groups) := BGB.Inventory.numberingInputs inventory
    let groupKeys ← BGB.Inventory.checkNumbering individual groups lastNumber
    pure (BGB.Inventory.summaryTsv inventory ++ s!"\nnumbering\t{lastNumber}\t{groupKeys}")
  match result with
  | .ok summary =>
    IO.println summary
    return 0
  | .error message =>
    IO.eprintln ("BGB-Inventar abgelehnt: " ++ message)
    return 2

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--bgb", path] => return ← checkBgbInventory path
  | ["--packages"] => IO.println (PackageReport.summary BGB.packages)
  | ["--packages", "--json"] => IO.println (PackageReport.json BGB.packages)
  | ["--package", id] =>
    match BGB.packages.find? (·.id == id) with
    | some package => IO.println (PackageReport.json [package])
    | none =>
      IO.eprintln ("Unbekannte Paket-ID: " ++ id)
      return 2
  | ["--json"] => IO.println demoJson
  | ["--case", id] | ["--case", id, "--json"] =>
    match allCases.find? (·.situation.id == id) with
    | some c => IO.println (if args.contains "--json" then caseJson c else caseText c)
    | none =>
      IO.eprintln ("Unbekannte Fall-ID: " ++ id)
      return 2
  | [] =>
    IO.println s!"GermanLegalLean · {allCases.length} demonstrierte Fälle"
    IO.println s!"Normenstand {pinnedNormSet}"
    let count := (finiteCases.filter fun c => !conflictFree c).length
    IO.println s!"Endlicher Prüfbereich: {finiteCases.length} Fälle, {count} Konflikte"
    IO.println s!"Fiktive Änderung zu § 110: {(paid.assess .baseline .hypotheticalAmendment).conflictPairs.length} Konflikt"
    IO.println ("Fall-IDs: " ++ String.intercalate ", " (allCases.map (·.situation.id)))
    IO.println usage
  | ["--help"] => IO.println usage
  | _ =>
    IO.eprintln usage
    return 2
  return 0
