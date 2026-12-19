#!/usr/bin/env bash
# Prepare a deliberately different solution for a statement-mismatch control.
# Run after the positive comparator, leaving both real sources untouched.
set -euo pipefail
cd "$(dirname "$0")/.."
base="$PWD/.lake/negative"
mkdir -p "$base"
python3 - "$base" <<'PY'
import sys
from pathlib import Path
s=Path('Solution.lean').read_text()
old='theorem frozenForward : BoffaTheory.ConZF → BoffaTheory.ConBoffa :=\n  BoffaTheory.conBoffa_of_conZF'
assert s.count(old)==1
(Path(sys.argv[1])/'Negative.lean').write_text(s.replace(old,'theorem frozenForward : True := True.intro'))
PY
mapfile -t names < <(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"], sep="\n")')
path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$base:$path"
lean --trust=0 -R "$base" -o "$base/Negative.olean" "$base/Negative.lean"
leanexport Negative -- Quot Quot.mk Quot.lift Quot.ind "${names[@]}" \
    propext Classical.choice Quot.sound \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble \
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList \
    Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam \
    semiOutParam outParam >"$base/Negative.ndjson"
echo "Negative control ready. Use --solution-from-export=.lake/negative/Negative.ndjson only for the negative test."
