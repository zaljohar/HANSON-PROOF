#!/usr/bin/env bash
# Run from a fresh extraction with the pinned Mathlib prepared.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH BOFFA_PACKAGES
sdk=$(lean --print-prefix)
export PATH="$sdk/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p evidence
lake build Boffa
lake env lean --run scripts/Roots.lean > .lake/AllBoffa.ndjson
python3 scripts/coverage.py
args=(check --from-export=.lake/AllBoffa.ndjson --paranoid)
rc=0
if [[ "${OUTER_BWRAP:-0}" = 1 ]]; then
  bwrap --unshare-all --die-with-parent --new-session --ro-bind / / \
    --tmpfs /run --dir /run/user --tmpfs /tmp --dev /dev --proc /proc \
    --bind "$PWD" "$PWD" --chdir "$PWD" "$sdk/bin/lake" "${args[@]}" \
    >evidence/all-boffa.log 2>&1 || rc=$?
else
  "$sdk/bin/lake" "${args[@]}" >evidence/all-boffa.log 2>&1 || rc=$?
fi
echo "$rc" >evidence/all-boffa.exit
tail -20 evidence/all-boffa.log
[[ "$rc" = 0 ]]
[[ $(grep -c 'kernel accepts the solution' evidence/all-boffa.log) = 6 ]]
grep -Fq 'Uses axioms:' evidence/all-boffa.log
