#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
clean=0
check_reports=0
statute=bgb
while [[ "$#" -gt 0 ]]; do
  case "$1" in
    --clean) clean=1 ;;
    --check-reports) check_reports=1 ;;
    --statute)
      shift
      statute="${1:-}"
      if [[ "$statute" != bgb && "$statute" != hgb ]]; then
        printf '%s\n' 'Erwartetes Gesetz: bgb oder hgb.' >&2
        exit 2
      fi
      ;;
    *)
      printf '%s\n' 'Verwendung: bash scripts/verify.sh [--clean] [--check-reports] [--statute bgb|hgb]' >&2
      exit 2
      ;;
  esac
  shift
done

sync_visualizations() {
  if ((check_reports)); then
    python3 scripts/check_generated_reports.py "$statute"
    if ! command -v bun >/dev/null; then
      printf '%s\n' 'Bun wird für die Prüfung des Visualisierungsindexes benötigt.' >&2
      return 1
    fi
    (cd web && bun run reports:sync --check)
  elif command -v bun >/dev/null; then
    (cd web && bun run reports:sync)
  else
    printf '%s\n' 'Lean-Berichte erstellt. Visualisierungsindex mit cd web && bun run reports:sync aktualisieren.'
  fi
}

if [[ "$statute" == hgb ]]; then
  if [[ ! -f scripts/verify_hgb.py ]]; then
    printf '%s\n' 'Der HGB-Prüfer ist in diesem Checkout nicht vorhanden.' >&2
    exit 2
  fi
  if ((clean)); then
    python3 scripts/verify_hgb.py --clean
  else
    python3 scripts/verify_hgb.py
  fi
  sync_visualizations
  exit
fi

if ((clean)); then lake clean; fi

audit_jobs="${GLL_AUDIT_JOBS:-2}"
if [[ ! "$audit_jobs" =~ ^[1-9][0-9]?$ ]]; then
  printf '%s\n' 'GLL_AUDIT_JOBS muss eine positive Zahl zwischen 1 und 99 sein.' >&2
  exit 2
fi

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
audit_failed=0
for ((start = 0; start < ${#audit_parts[@]}; start += audit_jobs)); do
  batch_pids=()
  for part in "${audit_parts[@]:start:audit_jobs}"; do
    lake env lean "$part" > "${part%.lean}.log" 2>&1 &
    batch_pids+=("$!")
  done
  for ((index = 0; index < ${#batch_pids[@]}; index++)); do
    if ! wait "${batch_pids[index]}"; then
      part="${audit_parts[start + index]}"
      printf 'Lean-Paketaudit fehlgeschlagen in %s\n' "${part##*/}" >&2
      sed -n '/error:\|Stack overflow\|Aborted/p' "${part%.lean}.log" >&2
      tail -30 "${part%.lean}.log" >&2
      audit_failed=1
    fi
  done
  if ((audit_failed)); then
    exit 1
  fi
done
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
python3 scripts/verify_tax.py --inventory > "$scratch_dir/steuerrecht-inventar.json"
python3 scripts/verify_tax.py --report "$scratch_dir/steuerrecht.md"
python3 scripts/check_verify_inputs.py check "$snapshot"
mv "$scratch_dir/axioms.txt" "$scratch_dir/demo.json" "$scratch_dir/demo.md" \
  "$scratch_dir/steuerrecht-inventar.json" "$scratch_dir/steuerrecht.md" \
  "$scratch_dir/fassungsvergleich.json" "$scratch_dir/bgb-pakete-axiome.txt" \
  "$scratch_dir/bgb-pakete.json" "$scratch_dir/bgb-pakete.md" "$scratch_dir/bgb-pakete-faelle.json.gz" reports/

sync_visualizations
