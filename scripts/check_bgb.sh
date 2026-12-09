#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p reports
scratch_dir="$(mktemp -d .bgb-inventory.XXXXXX)"
trap 'rm -rf -- "$scratch_dir"' EXIT

python3 scripts/bgb_inventory.py prepare "$scratch_dir/inventory.tsv"
lake exe legal-demo --bgb "$scratch_dir/inventory.tsv" > "$scratch_dir/check.tsv"
python3 scripts/bgb_inventory.py report "$scratch_dir/inventory.tsv" "$scratch_dir/check.tsv" \
  "$scratch_dir/bgb-inventar.json" "$scratch_dir/bgb-inventar.md"
mv "$scratch_dir/bgb-inventar.json" "$scratch_dir/bgb-inventar.md" reports/
printf '%s\n' 'BGB-Inventur geprüft. Berichte in reports/bgb-inventar.md und reports/bgb-inventar.json.'
