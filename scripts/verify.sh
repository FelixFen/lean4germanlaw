#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
usage='Verwendung: bash scripts/verify.sh [--clean] [--check-reports] [--statute bgb|hgb] [--package PAKET-ID]...'
clean=0
check_reports=0
statute=bgb
selected=()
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
    --package)
      if (($# < 2)) || [[ ! "$2" =~ ^[a-z0-9][a-z0-9-]*$ ]]; then
        printf '%s\n' "$usage" >&2
        exit 2
      fi
      selected+=("$2")
      shift
      ;;
    *)
      printf '%s\n' "$usage" >&2
      exit 2
      ;;
  esac
  shift
done

if ((${#selected[@]})) && { ((check_reports)) || [[ "$statute" != bgb ]]; }; then
  printf '%s\n' '--package prüft BGB-Pakete ohne Abgleich der gespeicherten Berichte.' >&2
  exit 2
fi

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

if ((${#selected[@]})); then
  # Partial check for package iterations: builds only the demo and the audited modules,
  # audits and checks only the selected packages and leaves reports/ untouched.
  package_args=()
  for id in "${selected[@]}"; do
    package_args+=(--package "$id")
  done
  audit="$scratch_dir/PackageAudit.lean"
  python3 scripts/verify_packages.py prepare-audit "$audit" "${package_args[@]}"
  audit_modules=()
  while IFS= read -r module; do
    audit_modules+=("$module")
  done < <(sed -n 's/^import //p' "$audit")
  lake build legal-demo "${audit_modules[@]}"
  if ! lake env lean "$audit" > "${audit%.lean}.log" 2>&1; then
    report_audit_failure "$audit"
    exit 1
  fi
  lake exe legal-demo --packages --json > "$scratch_dir/packagerun.json"
  python3 scripts/verify_packages.py verify-selected "${audit%.lean}.log" "$scratch_dir/packagerun.json" \
    "${package_args[@]}"
  python3 scripts/check_verify_inputs.py check "$snapshot"
  printf '%s\n' "Teilprüfung bestanden für: ${selected[*]}" \
    'Das ist keine vollständige Prüfung. Übersprungen wurden die Axiomprüfung von Trust und' \
    'PackageCounterexamples, die Demo, Quellen- und Fassungsprüfung, Audit und Abgleich' \
    'der übrigen Pakete und die BGB-Inventur.' \
    'reports/ ist unverändert. Vor dem Push: bash scripts/verify.sh'
  exit 0
fi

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
python3 scripts/verify_tax.py --inventory > "$scratch_dir/steuerrecht-inventar.json"
python3 scripts/verify_tax.py --report "$scratch_dir/steuerrecht.md"
python3 scripts/check_verify_inputs.py check "$snapshot"
mv "$scratch_dir/axioms.txt" "$scratch_dir/demo.json" "$scratch_dir/demo.md" \
  "$scratch_dir/steuerrecht-inventar.json" "$scratch_dir/steuerrecht.md" \
  "$scratch_dir/fassungsvergleich.json" "$scratch_dir/bgb-pakete-axiome.txt" \
  "$scratch_dir/bgb-pakete.json" "$scratch_dir/bgb-pakete.md" "$scratch_dir/bgb-pakete-faelle.json.gz" reports/

sync_visualizations
