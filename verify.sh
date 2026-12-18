#!/usr/bin/env bash
# Reproduce against the checkpoint's own bundled source dependencies.
set -euo pipefail
cd "$(dirname "$0")"
rev=30f028986de642740c8dc32e5e98e7b645fa2b9c
mkdir -p .lake
if [[ ! -d .lake/checkpoint ]]; then
  curl -fLsS --retry 3 "https://codeload.github.com/zaljohar/HANSON-PROOF/tar.gz/$rev" -o .lake/checkpoint.tar.gz
  echo '996fe285bbdf591e43e05734282dc5d78db7de4760b9957005deea55d14cff1f  .lake/checkpoint.tar.gz' | sha256sum -c -
  tar -xzf .lake/checkpoint.tar.gz -C .lake
  mv ".lake/HANSON-PROOF-$rev" .lake/checkpoint
fi
python3 - <<'PY'
import json
m = json.load(open('lake-manifest.json'))
for p in m['packages']:
    sub = '' if p['name'] == 'BoffaLean' else '/.lake/packages/' + p['name']
    p.update(type='path', dir='.lake/checkpoint' + sub)
with open('.lake/source.json','w') as out:
    json.dump(m,out)
PY
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lean --version
lake --packages=.lake/source.json build ZFBridge
lake --packages=.lake/source.json env lean --trust=0 -DwarningAsError=true Audit.lean
lake --packages=.lake/source.json env lean --trust=0 --run Replay.lean
