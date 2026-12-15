# Replaying the verification

The [endpoint list](endpoints.txt) covers 58 declarations, including the construction, both Berkeley embeddings, the graph, the forcing, the symmetric interpretation, coding, recovery and the elementary chain. All dependencies are included in the export. The [route audit](Routes.lean) separately traverses both the types and bodies of kernel declarations to check that the direct proof is used. The earlier ZF forward theorem and its corollaries must be absent.

## From a source build

Use the matching Linux Lean 4.36.0 distribution with the bundled checkers on PATH. Python 3, zstd, GNU coreutils and a functional bubblewrap installation are needed. Run from the project root. The first command performs all native checks. The next two run both suites of external checks. The last command additionally replays every safe project declaration selected by the audit.

```sh
v=verification/current/independent
python3 scripts/verify.py
bash "$v/check.sh"
bash "$v/frozen/reproduce.sh"
bash "$v/whole/check.sh"
```

On hosts without /run/user, run these two lines before the sandboxed checks if the mount point causes a failure.

```sh
chmod +x verification/current/independent/frozen/isolated-run.sh
export COMPARATOR_BWRAP="$PWD/verification/current/independent/frozen/isolated-run.sh"
```

The supplied [wrapper](frozen/isolated-run.sh) gives bubblewrap a private empty /run mount and passes all original isolation arguments through. The recorded checks ran with this wrapper. They require working user namespaces or a suitably installed bubblewrap.

## Checks and receipts

* [check.sh](check.sh) exports the project through the official Lean 4.36.0 writer, inventories the declarations and axioms, runs NanoDa with unpermitted axioms treated as hard errors, and runs [Lake in paranoid mode](paranoid.log). Failure by any checker makes the script fail. [Binary hashes](checker-binaries.sha256) identify the Linux tools.
* The frozen comparison uses the [challenge](frozen/Challenge.lean) and [solution](frozen/Solution.lean) with the [original statement names and axiom allowlist](frozen/comparator.json). It compares the explicit countable shift, the quantified construction and the ground inputs. Lake replays the solution with all five external checkers and the default kernel. See [log](frozen/comparator.log) and [export digests](frozen/exports.sha256).
* [AllSafe.lean](whole/AllSafe.lean) selects the same namespace and safety criteria as Audit.lean and invokes LeanExport.dumpEnv. The coverage script counts private declarations, constructors and recursors as well as definitions and theorems. Its [counts](whole/coverage.log) can be compared with the native audit. The secondary [full log](whole/full.log) records the checkers' results.
* The different tools count inductive blocks, recursors and supporting declarations differently. Each check within a suite receives the same export. The con-leche and con-ron logs identify verified mode and report their handling of the syntax block and Nat.mul.
* The native [scope check](../semantic/Scope.lean) separately proves a consequence about external ill-foundedness and diagonal Separation. It lives outside the Boffa aggregate and the 58 selected endpoints.

## Replay without compiling Mathlib

The companion Berkeley-Replay.zip contains the exact three compressed endpoint and frozen comparison files. Extract it and run `bash replay.sh`. The script checks their SHA-256 values, reruns the inventory and strict NanoDa check, then runs both Lake suites. It needs no project build. The wider namespace export can be regenerated from source with the fourth command above.
