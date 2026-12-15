#!/usr/bin/env bash
# Run after building the project. Use the pinned 4.36.0 lake on PATH or pass
# its path as the single argument. Lake honors COMPARATOR_BWRAP for isolation.
set -euo pipefail
if (( $# > 1 )); then
  echo "Usage: bash $0 [/path/to/lean-4.36.0-linux/bin/lake]" >&2
  exit 2
fi
lake_bin=$(command -v "${1:-lake}")
[[ "$lake_bin" = /* ]] || lake_bin="$PWD/$lake_bin"
if [[ ${COMPARATOR_BWRAP:-} = */* && $COMPARATOR_BWRAP != /* ]]; then
  export COMPARATOR_BWRAP="$PWD/$COMPARATOR_BWRAP"
fi
origin=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$origin/../../../.."
scratch=$(mktemp -d)
printf 'Comparator exports will be kept in %s\n' "$scratch"

# Build the two wrappers independently and use the exporter bundled with Lean.
"$lake_bin" --packages=local.json env bash -s -- "$origin" "$scratch" <<'EXPORT'
set -euo pipefail
origin=$1
scratch=$2
export LEAN_PATH="$scratch:$LEAN_PATH"
# Match Lake.CLI.Check.compareIt, including the builtins for Quot.sound,
# the three permitted axioms and all primitive comparator targets.
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  frozenShift frozenRoute frozenGround
  propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam
)
for m in Challenge Solution; do
  "$LEAN_SYSROOT/bin/lean" --trust=0 -R "$origin" -o "$scratch/$m.olean" "$origin/$m.lean"
  "$LEAN_SYSROOT/bin/leanexport" "$m" -- "${targets[@]}" > "$scratch/$m.ndjson"
done
EXPORT
(cd "$scratch" && sha256sum Challenge.ndjson Solution.ndjson) > "$origin/exports.sha256"

compare=("$lake_bin" comparator --paranoid --config="$origin/comparator.json"
         --challenge-from-export="$scratch/Challenge.ndjson"
         --solution-from-export="$scratch/Solution.ndjson")
{
  if [[ -n ${COMPARATOR_BWRAP:-} ]]; then
    printf 'COMPARATOR_BWRAP=%q ' "$COMPARATOR_BWRAP"
  fi
  printf '%q ' "${compare[@]}"
  printf '\n'
} > "$origin/comparison-command.txt"
status=0
"${compare[@]}" > "$origin/comparator.log" 2>&1 || status=$?
printf '%s\n' "$status" > "$origin/comparator.exit"
(
  cd "$origin"
  sha256sum comparator.json Challenge.lean Solution.lean reproduce.sh isolated-run.sh \
    comparison-command.txt exports.sha256 comparator.log comparator.exit > comparator.sha256
)
cat "$origin/comparator.log"
exit "$status"
