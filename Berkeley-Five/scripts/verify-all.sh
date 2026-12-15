#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
v=verification/current/independent
python3 scripts/verify.py
bash "$v/check.sh"
bash "$v/frozen/reproduce.sh"
echo 'NATIVE_AND_FIVE_LOCKS_PASS'
