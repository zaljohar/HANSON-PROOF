# Boffa and NF on Lean 4.36.0

This standalone port of the proof on [complete](https://github.com/zaljohar/HANSON-PROOF/tree/complete) passed the stock **lake comparator --paranoid** command on Linux x86-64. Both the Boffa and NF consistency implications are in the 15-target comparison. The original repository remains unchanged.

## Results of this run

| Check | Observed result |
| --- | --- |
| Recompile under Lean 4.36.0 with `--trust=0` | 336 components and the aggregate passed, with 144 nonblocking warnings |
| Source coverage | 3,519 named theorems, all component imports accounted for, no forbidden source tokens detected |
| `Main.lean`, `FrozenComponents.lean`, `Signatures.lean`, `SemanticChecks.lean`, `Audit.lean` | All five files passed |
| Dependency audit of the Boffa namespace | 10,578 safe declarations, only `propext`, `Classical.choice` and `Quot.sound` |
| Combined comparison | All 15 target statements matched. All six kernels accepted the solution. Exit 0 |
| Negative control | Replacing the forward theorem with a proof of True failed at `frozenForward`, as expected. Exit 1 |

The end of [evidence/comparator.log](evidence/comparator.log) shows each acceptance and the final verdict. Lake built both wrappers and generated both exports itself. The positive run used no supplied export, checker patch, extra axiom, disabled sandbox or custom kernel setting. The six executables were leanchecker-paranoid, lean4lean, nanoda_bin, con-leche, con-ron and leanchecker. Their hashes and the hashes of the compiler, Lake, exporter and shared libraries match the Lean 4.36.0 release archive as recorded in [stock-sdk.txt](evidence/stock-sdk.txt).

The comparator replays the proof dependencies of the selected targets. Both sides import the ported project through ReferenceNF, so the result is a comparison of statements in shared definitions. The independent clean source build covers all modules. The semantic interface file tests specific Lean properties. This run makes no new claim of independent human review or a repetition of the seven semantic audits.

## Reproduce

Use a fresh extraction on Linux with Lean 4.36.0, Git, Python 3, Bash, zstd and bubblewrap. The host must support the user namespaces required by bubblewrap. The release and library versions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Mathlib is fetched by Lake. Its sources and compiled caches are omitted from this archive.

With elan installed, these commands run the principal test in the project root.

```bash
elan toolchain install leanprover/lean4:v4.36.0
lean --version
lake exe cache get
lake comparator --paranoid
```

For the source scan, independent clean project build, axiom checks, comparator and deliberate mismatch, run the following after preparing Mathlib. It writes new logs into evidence, so use a fresh working copy to preserve the originals.

```bash
bash scripts/replay.sh
```

The Cloud host required an additional outer bubblewrap namespace to provide the missing /run/user mount. On a similar host, use `OUTER_BWRAP=1 bash scripts/replay.sh`. This retains Lake’s own inner sandbox. The optional environment variable `EXTRA_PROJECT_CHECK=1` also runs `lake check --paranoid` on the full default import environment, a separate and more expensive test. Only the negative control uses an externally generated solution export.

To inspect the included receipts without rebuilding, run `python3 scripts/receipts.py`. It checks source hashes, exit codes and recorded messages. To compare an installed x86-64 Linux SDK to the [release](https://github.com/leanprover/lean4/releases/tag/v4.36.0), run `python3 scripts/sdk_check.py /path/to/lean-4.36.0-linux.tar.zst`.

## Source history and changes

All 349 base hashes in the supplied GitHub verification artifact matched the [proof source](https://github.com/zaljohar/HANSON-PROOF/tree/51eb7bde2947d9a0f04963bf6f45733eb74949ca) used for this port. The aggregate Boffa.lean is unchanged. In 28 of the 336 components the port adapts notation, proofs or library interfaces. OrdinalCoding uses the current order-isomorphic ordinal carrier. The old limit predicate expands to IsSuccLimit. The only NF proof change splits simplification and exact application in graphMembership_iso. Audit.lean uses explicit natural-number counters.

The 15-target suite comes from the archived NF audit. The configuration and ReferenceNF are unchanged. Both wrappers omit the obsolete 4.19 definitions of eagerReduce and String.ofList, which Lean 4.36 supplies. All theorem statements and wrapper proofs are otherwise byte-identical. The four NF targets include the direct invocation of Boffa.NewFoundations.conNF_of_conZF in Solution.lean. See [comparator.json](comparator.json) for the entire list.

The [review diff](evidence/lean436.diff) covers the component edits, Audit.lean, toolchain settings, wrappers and comparator configuration relative to the proof checkout. It passed git apply --check there. The standalone project also includes verification scripts and logs. The original 4.19 workflows, bundled dependencies and papers remain in the upstream repository.

## Additional replay by defining module

The second successful command was `lake check --from-export=.lake/AllBoffa.ndjson --paranoid`. It replayed a separate export covering every distinct safe constant declared by the 336 Boffa components, including private and generated names, and the dependencies Lean exported for them. All six unmodified checkers accepted it. See [all-boffa.log](evidence/all-boffa.log) and [the coverage report](evidence/coverage.json).

[Roots.lean](scripts/Roots.lean) selects by defining module and calls Lean 4.36.0's bundled LeanExport.dumpEnv directly. Every component was present. Of 11,538 recorded entries, 41 partial and 5 unsafe implementation entries were excluded as logical roots. The 11,492 remaining entries yielded 11,470 distinct safe names because some generated theorems have the same name in multiple modules. This inventory includes declarations outside the Boffa namespace. The [coverage script](scripts/coverage.py) independently decoded names, checked that all 11,470 occur in the export, and found the three permitted axioms. The file includes 21,783 names with dependencies. Checkers report different counts because inductive blocks contain multiple names and quotient primitives receive special treatment.

To rerun from source after preparing Mathlib, use `bash scripts/replay-modules.sh`. To replay the exact preserved export on a Linux host with the pinned SDK and bubblewrap, run the following in a fresh extraction.

```bash
xz -dk AllBoffa.ndjson.xz
python3 scripts/receipts.py
lake check --from-export=AllBoffa.ndjson --paranoid
```

The first procedure ties the run to freshly built sources. The second checks the archived export and its SHA-256.

## Separate full-import environment test

The optional command `lake check --paranoid` without a supplied export exited 1. It includes the entire default import environment, including many unrelated library declarations. Lean4Lean reported 227,662 declarations. Five checkers accepted this export. NanoDa exited with code 137 and identified no failing declaration. The 16 GiB memory group reached its limit and recorded one out-of-memory kill. This is consistent with a resource failure, though the counters do not identify the individual process. The broad test remains incomplete. Its [raw log](evidence/full-imports/project-check.log), [exit code](evidence/full-imports/project-check.exit) and [resource counters](evidence/full-imports/resource-counters.txt) are preserved separately. To obtain a clean verdict for that extra scope, repeat the command on a host with more memory.

The two successful results above have their own scopes, commands, exit codes and logs. NanoDa accepted both.
