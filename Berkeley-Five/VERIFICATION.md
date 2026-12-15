# Berkeley cardinal proof · five verification locks

**All five locks passed on Lean 4.36.0.** The stock Lake checker and the frozen statement comparator both exited with status 0 under `--paranoid`. All five bundled external checkers and Lean’s default kernel accepted the 58-endpoint export, the frozen solution and a separate export of every safe project declaration.

## Repository checks

| Lock | Result | Evidence |
|---|---|---|
| Frozen statement comparator | **PASS** | `frozenShift`, `frozenRoute` and `frozenGround` matched. The comparator accepted the solution after all six kernel runs. |
| leanchecker-paranoid | **PASS** | Replayed the endpoint export and its dependencies. |
| con-leche | **PASS** | Accepted 10,797 declarations on the endpoint export in verified mode. |
| con-ron | **PASS** | Accepted 10,797 declarations on the endpoint export in verified mode. |
| NanoDa and Lean4Lean | **PASS** | The extra strict NanoDa replay checked 11,467 declarations without errors. Lean4Lean checked 10,798 on the same file, including dependencies. |

The tools count inductive types, constructors, recursors and support records differently. The original logs are reproduced below. The source package contains the exact commands, binary hashes, input digests, scripts and exit codes under `verification/current/independent`.

## What the result covers

`Berkeley.construction` proves the original `Berkeley.Construction` obligation. `Berkeley.main` assumes syntactic consistency of ZF with two Berkeley cardinals. It produces a countable model of ZF with an external automorphism taking the Scott cardinal of some set to the Scott cardinal of its internal power set. The proof does not establish the consistency hypothesis itself.

All 336 component modules built with trust level zero. The audit of the Boffa and Berkeley namespaces covered **12,480 safe declarations**, including **9,146 theorems**. The only Lean axioms were `propext`, `Classical.choice` and `Quot.sound`. No placeholders were found. The separate all-declarations export contained 19,580 declaration records when constructors and recursors are counted individually. Its inventory matched the native audit for both project counts and the axiom list.

The dependency audit followed both types and proof terms. It confirmed both Berkeley applications and the graph, forcing, symmetry, coding, recovery and elementary-chain steps. It excluded the previous ZF forward proof, the via-ZF corollaries and the object-language choice axiom from the main route. The project README maps these Lean results to the supplied PDF. Checking that the mathematical translation captures the author's intent remains a matter of mathematical review.

## Why the two earlier checks now pass

The original Lean 4.19.0 export stopped at a prelude definition. Its `Nat.ble 0 y` splits on `y`, while the two verified checkers expect this expression to reduce to true with `y` still a variable. The new build uses matching Lean and Mathlib 4.36.0 releases. Its fresh export was produced directly by Lean's bundled writer. The 4.19 export remains a separate artifact with its original results.

The port touched 21 of 336 component files, including six Berkeley modules. The changes cover updated library names, syntax, imports, explicit arguments and proof elaboration. The library build uses Lean's backward-compatibility option `backward.isDefEq.respectTransparency=false` for elaboration. All checkers used their stock kernels. Both con-leche and con-ron reported `--verified`. The sandbox wrapper adds a private mount for /run on this host and retains all original isolation flags.

The main construction file, route file, frozen components, signature tests, list of 58 endpoints and comparator configuration are byte-identical to Berkeley-Direct.zip. All eight previously frozen declaration sections retained their SHA-256 digests. Inspect `verification/current/lean436.patch` for every change to a project module. The build log retains nonfatal library deprecation, module syntax and linter warnings.

## Reproduce

With Linux Lean 4.36.0 on PATH, Python 3, zstd, GNU coreutils and working bubblewrap isolation, extract one of the following packages.

* **Berkeley-Replay.zip** includes the three compressed proof exports for the 58 endpoints and frozen comparison. Run `bash replay.sh`. This was retested from a fresh ZIP extraction through the final `FIVE_LOCKS_PASS` message.
* **Berkeley-Five.zip** contains the complete sources, the PDF, pinned dependency trees and verification records. Retain hidden files and run `bash scripts/verify-all.sh`. To regenerate and check the wider namespace export, also run `bash verification/current/independent/whole/check.sh`. Special host setup is documented in the independent checks guide.
* **safe.ndjson.zst** is the separate all-declarations export. Use `zstd -d safe.ndjson.zst` and `lake check --paranoid --from-export=safe.ndjson` to replay it directly.

The supporting source came from public [HANSON-PROOF checkpoint 46](https://github.com/zaljohar/HANSON-PROOF/tree/a7714bca1a4b51cc7879e182585392bf8f683989) because the original repository attachment exceeded the transfer limit. Identity with that attachment was not verified. The supplied PDF is included unchanged.

## Raw new verification logs

### Endpoint replay

```text
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 10798 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-leche: accepted 10797 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-ron: accepted 10797 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: propext, Quot.sound, Classical.choice
```

### NanoDa with the strict axiom allowlist

```text
Checked 11467 declarations with no errors
```

### Three frozen statements

```text
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 10543 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-leche: accepted 10542 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: 2 declarations hoisted ahead of the pinned Nat operations they ground: Nat.mul._f, Nat.mul
con-ron: accepted 10542 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

### All safe declarations

```text
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 18739 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: accepted 18738 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 18738 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Uses axioms: Classical.choice, Quot.sound, propext
```

### All-declarations inventory

```text
Exported declarations including transitive dependencies 19580
Axioms ['Classical.choice', 'Quot.sound', 'propext']
Project declarations by kind {'ctors': 105, 'recs': 73, 'types': 73, 'def': 3083, 'thm': 9146}
Project declarations 12480
COVERAGE_PASS
```

## SHA-256 of uncompressed inputs

```text
c13ff41dd5ef38f6401553538e6a3158da44ca6c65a573ec5578094a6a86e08d  endpoints.ndjson
15412a0a0b5494eb708a117d5e898caee30255855633079cf0d204712518c844  Challenge.ndjson
250bca1216c4070d8baab2877a9ebf56d04ae27d3ef144fd17b86c5566208501  Solution.ndjson
06572a862e9d2a7b94e719d972d7bc001744315972e2b1ed329884c25e528758  safe.ndjson
```
