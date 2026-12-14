# Independent checker receipts

The proof and its dependency closure were exported from the pinned Lean 4.19.0 / Mathlib build. The compressed NDJSON contains the forward theorem, the converse and the countable-model theorem. The export includes precisely the axiom declarations `propext`, `Classical.choice` and `Quot.sound`.

From this directory, recover and hash the checked input:

```sh
zstd -d endpoints.ndjson.zst
sha256sum -c endpoint-export.sha256
```

The NDJSON writer in `exporter` adapts the Lean 4.36.0 distribution's LeanExport/Basic.lean to the Lean 4.19.0 API. Its representation of the export format and its declaration data are those of the respective tools. Build it with the pinned Lean 4.19.0 on PATH. With the project already built, run the following from the repository root:

```sh
lake --packages=local.json env verification/current/independent/exporter/.lake/build/bin/leanexport419 Boffa -- Boffa.BoffaTheory.conBoffa_of_conZF Boffa.BoffaTheory.conZF_of_conBoffa Boffa.BoffaTheory.countableShift_of_countableZF
```

## Executed checker commands

The bundled Lean 4.36.0 checker suite was used on the exported proof. These commands take the static export as input.

| Checker | Command | Recorded result |
| --- | --- | --- |
| leanchecker-paranoid | `leanchecker-paranoid --from-export endpoints.ndjson` | Exit 0, default kernel accepts the solution. Direct 4.19.0 OLean loading had an incompatible header. |
| con-leche | `con-leche --verified --jobs=4 endpoints.ndjson` | Exit 2, declined the pinned prelude's `Nat.ble` as a nonstandard structural natural-number operation. |
| con-ron | `con-ron --verified --jobs=4 endpoints.ndjson` | Exit 2, declined the same prelude definition. |
| NanoDa | `nanoda_bin nanoda-config.json` | Exit 0, checked 11,708 declarations with no errors under the three-axiom allowlist. |

Lean4Lean built from digama0/lean4lean at `f8cd3d35aef16051be87af9a13721ed1863ea1a0` replayed every project module with exit 0 under the pinned compiler. The invocation was `lake --packages=local.json env /path/to/lean4lean Boffa` in the repository root. This replays each module with its compiled imports. The fresh replay of the entire dependency environment stopped at the checker’s primitive-definition check for `Nat.gcd`. The bundled Lean 4.36.0 Lean4Lean also stopped importing the original export because its string-literal checker expects `String.ofList`. The project-module replay is the scope of the successful Lean4Lean check.

The repo's `FrozenComponents.lean` independently elaborates the expected statements using the pinned Mathlib and Lean at trust level zero. Lake Comparator 4.36.0 accepted the three frozen statements and replayed their proof. It used `--challenge-from-export` and `--solution-from-export` with the two prebuilt NDJSON files. The Cloud kernel refused to set up the UID map for `bwrap`, so the successful run used `--inadvisably-no-sandbox` on the static exports. It did not build or execute project code. The comparator accepted the allowed axioms and replayed the solution with Lean's kernel. The `frozen` directory contains inputs for the additional Lake comparator run. The two compatibility definitions there let the newer comparator inspect the identifiers it expects. The project and the source endpoint export do not depend on these definitions. The source-built con-ron at `f1fc233df3ac73d3204c68b12c818e93a73f3af6` also declined `Nat.ble`. In the pinned prelude, the zero-left branch is split into equations for zero and successor on the right. The checkers require the zero-left equation with an arbitrary right argument.
