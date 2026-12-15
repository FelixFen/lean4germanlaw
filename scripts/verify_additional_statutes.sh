#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
for statute in stgb agg gmbhg prodhaftg weg gewschg kschg uwg zag inso zpo dsgvo bdsg; do
  python3 "scripts/verify_${statute}.py"
done
