#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
if [[ "${1:-}" == "--clean" ]]; then
  lake clean
elif [[ "$#" != 0 ]]; then
  printf '%s\n' 'Verwendung: bash scripts/verify.sh [--clean]' >&2
  exit 2
fi

lean --version
lake --version
lake build
mkdir -p reports
scratch_dir="$(mktemp -d reports/.verify.XXXXXX)"
trap 'rm -rf -- "$scratch_dir"' EXIT
lake env lean GermanLegalLean/Verification/Trust.lean > "$scratch_dir/axioms.txt"
lake env lean GermanLegalLean/Verification/PackageCounterexamples.lean >> "$scratch_dir/axioms.txt"
python3 - "$scratch_dir/axioms.txt" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1]).read_text()
names = set(re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:)", log, re.M))
source = "\n".join(Path(f"GermanLegalLean/Verification/{module}.lean").read_text()
                   for module in ("Trust", "PackageCounterexamples"))
checks = re.findall(r"^#print axioms (\S+)$", source, re.M)
if len(names) != len(checks) or not all(
    any(name == expected or name.endswith("." + expected) for name in names) for expected in checks
):
    raise SystemExit("Das Lean-Audit enthält nicht alle vorgesehenen Theoreme.")
allowed = {"propext", "Quot.sound", "Classical.choice"}
for axioms in re.findall(r"depends on axioms: \[([^\]]*)\]", log):
    unexpected = {a.strip() for a in axioms.split(",")} - allowed
    if unexpected:
        raise SystemExit(f"Unzulässige Axiomabhängigkeit: {unexpected}")
print(f"Axiomprüfung: {len(checks)} Theoreme")
PY
lake exe legal-demo --json > "$scratch_dir/demo.json"
python3 scripts/fetch_sources.py verify --demo "$scratch_dir/demo.json"
python3 scripts/fetch_sources.py compare-versions > "$scratch_dir/fassungsvergleich.json"
python3 scripts/render_report.py "$scratch_dir/demo.json" "$scratch_dir/demo.md"
python3 scripts/verify_packages.py prepare-audit-shards "$scratch_dir/package-audit"
shopt -s nullglob
audit_parts=("$scratch_dir/package-audit"/Part*.lean)
shopt -u nullglob
: > "$scratch_dir/bgb-pakete-axiome.txt"
for part in "${audit_parts[@]}"; do
  if ! lake env lean "$part" > "$scratch_dir/part-audit.txt" 2>&1; then
    printf 'Lean-Paketaudit fehlgeschlagen in %s\n' "${part##*/}" >&2
    sed -n '/error:\|Stack overflow\|Aborted/p' "$scratch_dir/part-audit.txt" >&2
    tail -30 "$scratch_dir/part-audit.txt" >&2
    exit 1
  fi
  cat "$scratch_dir/part-audit.txt" >> "$scratch_dir/bgb-pakete-axiome.txt"
done
printf 'Lean-Paketaudit in %s Prüfdateien kompiliert.\n' "${#audit_parts[@]}"
lake exe legal-demo --packages --json > "$scratch_dir/packagerun.json"
python3 scripts/verify_packages.py verify "$scratch_dir/bgb-pakete-axiome.txt" \
  "$scratch_dir/packagerun.json" "$scratch_dir/bgb-pakete.json" "$scratch_dir/bgb-pakete.md" \
  --case-archive "$scratch_dir/bgb-pakete-faelle.json.gz"
bash scripts/check_bgb.sh
mv "$scratch_dir/axioms.txt" "$scratch_dir/demo.json" "$scratch_dir/demo.md" \
  "$scratch_dir/fassungsvergleich.json" "$scratch_dir/bgb-pakete-axiome.txt" \
  "$scratch_dir/bgb-pakete.json" "$scratch_dir/bgb-pakete.md" "$scratch_dir/bgb-pakete-faelle.json.gz" reports/
