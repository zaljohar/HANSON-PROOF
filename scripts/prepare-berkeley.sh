#!/usr/bin/env bash
# Extract the pinned project into a new directory and check the tracked sources.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
dest=${1:?Supply a new absolute path for the test run}
[[ "$dest" = /* ]] || { echo "Use an absolute test directory" >&2; exit 2; }
cd "$root"
sha256sum -c Berkeley-Five.zip.sha256
mkdir "$dest"
unzip -q Berkeley-Five.zip -d "$dest"
cd "$dest/Berkeley-Five"
# The dependency bundle is in the ZIP. The other files are also in Git.
diff -qr --exclude=.lake "$root/Berkeley-Five" .
v=verification/current/independent
manifest="$PWD/$v/checker-binaries.sha256"
(cd "$(lean --print-prefix)/bin" && sha256sum -c "$manifest")
# Set aside the archived receipts so only freshly generated results are reported.
python3 - <<'PY'
from pathlib import Path
base = Path('verification/current')
for path in sorted(base.rglob('*')):
    if path.is_file() and (path.suffix in {'.exit', '.log', '.command', '.sha256'} or
       path.name in {'checks.json','source-sha256.json','receipt-sha256.json','comparison-command.txt'}):
        target = Path('../archived') / path.relative_to(base)
        target.parent.mkdir(parents=True, exist_ok=True)
        path.rename(target)
PY
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' Boffa/*.lean | LC_ALL=C sort -u)
test "${#modules[@]}" -gt 0
lake --packages=local.json exe cache get "${modules[@]}"
