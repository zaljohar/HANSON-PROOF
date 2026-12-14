#!/usr/bin/env bash
# Run with the pinned Lean on PATH and the project already built.
# Pass the Lean 4.36.0 Lake executable, then any comparator options.
set -euo pipefail
lake_for_comparator=${1:?Supply the Lean 4.36.0 Lake executable}
shift
origin="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
repo="$(cd "$origin/../../../.." && pwd)"
exporter_dir="$(cd "$origin/../exporter" && pwd)"
scratch="$(mktemp -d)"
printf 'Comparator exports and logs will be written to %s\n' "$scratch"
(
  cd "$exporter_dir"
  lake build leanexport419
)
cd "$repo"
export BOFFA_FROZEN_SOURCE="$origin"
export BOFFA_COMPARATOR_SCRATCH="$scratch"
export BOFFA_EXPORTER="$exporter_dir/.lake/build/bin/leanexport419"
lake --packages=local.json env bash -c '
  set -euo pipefail
  export LEAN_PATH="$BOFFA_COMPARATOR_SCRATCH:$LEAN_PATH"
  for m in Challenge Solution; do
    lean --trust=0 -R "$BOFFA_FROZEN_SOURCE" -o "$BOFFA_COMPARATOR_SCRATCH/$m.olean" "$BOFFA_FROZEN_SOURCE/$m.lean"
    "$BOFFA_EXPORTER" "$m" -- frozenForward frozenConverse frozenShift \
      eagerReduce Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd \
      Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight \
      Char.ofNat String String.ofList String.mk Char List optParam autoParam semiOutParam outParam \
      > "$BOFFA_COMPARATOR_SCRATCH/$m.ndjson"
  done
'
"$lake_for_comparator" comparator --config="$origin/comparator.json" \
  --challenge-from-export="$scratch/Challenge.ndjson" --solution-from-export="$scratch/Solution.ndjson" "$@"
