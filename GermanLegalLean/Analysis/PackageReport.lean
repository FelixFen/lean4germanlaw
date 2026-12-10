import GermanLegalLean.Analysis.Report
import GermanLegalLean.Statutes.BGB.Package

namespace GermanLegalLean.PackageReport

open BGB Report.Json

def findingJson (branch : Branch String) : String :=
  let guard := branch.guard
  let status := if branch.supported then "supported"
    else if guard.established false then "refuted" else "open"
  obj [
    ("id", str branch.id), ("sources", strings branch.sources), ("subject", str branch.subject),
    ("outcome", str branch.outcome), ("status", str status), ("eventAt", optional num branch.eventAt),
    ("witness", arrayOf Report.premiseJson guard.witnesses.eraseDups),
    ("refutedBy", arrayOf Report.premiseJson (guard.witnesses false).eraseDups),
    ("gaps", arrayOf Report.premiseJson guard.gaps.eraseDups),
    ("remainingCondition", if status == "open" then Report.remaining guard else "null")]

def caseJson (input : PackageCase) : String :=
  let premises := (input.premises ++ input.findings.flatMap (·.guard.premises)).eraseDups
  let issues := (input.issues ++ (Report.errorPremises premises).map (·.label)).eraseDups
  obj [
    ("id", str input.id), ("description", str input.description),
    ("asOf", optional num input.asOf), ("issues", strings issues),
    ("premises", arrayOf Report.premiseJson (premises.filter (·.basis != .comparison))),
    ("findings", arrayOf findingJson input.findings)]

def packageJson (package : Package) : String :=
  obj [("id", str package.id), ("title", str package.title), ("cases", arrayOf caseJson package.cases)]

def json (packages : List Package) (normSet : String := pinnedNormSet) : String :=
  obj [("schemaVersion", num 1), ("normSet", str normSet),
    ("profile", str Profile.baseline.id), ("packages", arrayOf packageJson packages)]

def summary (packages : List Package) (normSet : String := pinnedNormSet) : String :=
  String.intercalate "\n" <| s!"Normenstand {normSet}" :: packages.map fun package =>
    s!"{package.id} · {package.title} · {package.cases.length} Fälle"

end GermanLegalLean.PackageReport
