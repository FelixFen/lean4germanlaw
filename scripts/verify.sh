#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
if [[ "${1:-}" == "--clean" ]]; then
  lake clean
elif [[ "$#" != 0 ]]; then
  printf '%s\n' 'Verwendung: bash scripts/verify.sh [--clean]' >&2
  exit 2
fi

# Default: one audit file per available processor; GLL_AUDIT_JOBS overrides it.
default_jobs="$(getconf _NPROCESSORS_ONLN 2>/dev/null || true)"
if [[ ! "$default_jobs" =~ ^[1-9][0-9]*$ ]]; then
  default_jobs=2
elif ((default_jobs > 99)); then
  default_jobs=99
fi
audit_jobs="${GLL_AUDIT_JOBS:-$default_jobs}"
if [[ ! "$audit_jobs" =~ ^[1-9][0-9]?$ ]]; then
  printf '%s\n' 'GLL_AUDIT_JOBS muss eine positive Zahl zwischen 1 und 99 sein.' >&2
  exit 2
fi

report_audit_failure() {
  printf 'Lean-Paketaudit fehlgeschlagen in %s\n' "${1##*/}" >&2
  sed -n '/error:\|Stack overflow\|Aborted/p' "${1%.lean}.log" >&2
  tail -30 "${1%.lean}.log" >&2
}

lean --version
lake --version
mkdir -p reports
scratch_dir="$(mktemp -d reports/.verify.XXXXXX)"
trap 'rm -rf -- "$scratch_dir"' EXIT
snapshot="$scratch_dir/input-sha256.json"
python3 scripts/check_verify_inputs.py capture "$snapshot"
lake build
python3 scripts/check_verify_inputs.py check "$snapshot"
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
# Work queue: a free slot takes the next audit file. After a failure no further file is started.
audit_stop="$scratch_dir/package-audit/stop"
audit_status=0
printf '%s\0' "${audit_parts[@]}" | xargs -0 -n 1 -P "$audit_jobs" bash -c '
  [[ -e "$1" ]] && exit 0
  lake env lean "$2" > "${2%.lean}.log" 2>&1 && exit 0
  : > "${2%.lean}.failed"
  : > "$1"
  exit 1' gll-audit "$audit_stop" || audit_status=$?
audit_failed=0
for part in "${audit_parts[@]}"; do
  if [[ -e "${part%.lean}.failed" ]]; then
    report_audit_failure "$part"
    audit_failed=1
  fi
done
if ((audit_failed)); then
  exit 1
elif ((audit_status)); then
  printf 'Lean-Paketaudit abgebrochen (xargs-Status %s).\n' "$audit_status" >&2
  exit 1
fi
: > "$scratch_dir/bgb-pakete-axiome.txt"
for part in "${audit_parts[@]}"; do
  cat "${part%.lean}.log" >> "$scratch_dir/bgb-pakete-axiome.txt"
done
printf 'Lean-Paketaudit in %s Prüfdateien kompiliert.\n' "${#audit_parts[@]}"
lake exe legal-demo --packages --json > "$scratch_dir/packagerun.json"
python3 scripts/verify_packages.py verify "$scratch_dir/bgb-pakete-axiome.txt" \
  "$scratch_dir/packagerun.json" "$scratch_dir/bgb-pakete.json" "$scratch_dir/bgb-pakete.md" \
  --case-archive "$scratch_dir/bgb-pakete-faelle.json.gz"
bash scripts/check_bgb.sh
python3 scripts/check_verify_inputs.py check "$snapshot"
mv "$scratch_dir/axioms.txt" "$scratch_dir/demo.json" "$scratch_dir/demo.md" \
  "$scratch_dir/fassungsvergleich.json" "$scratch_dir/bgb-pakete-axiome.txt" \
  "$scratch_dir/bgb-pakete.json" "$scratch_dir/bgb-pakete.md" "$scratch_dir/bgb-pakete-faelle.json.gz" reports/
