# ZFBridge

Lean 4.19.0 proofs from the Scott-cardinal shift to the theory in
*ZF_F Exposition.txt*. The two main statements are

* `ZFBridge.same_carrier` converts any model of the expanded Boffa theory into
  a model of the target, preserving the carrier and membership relation.
* `ZFBridge.equiconsistency : ConZFF ↔ Boffa.BoffaTheory.ConZF` compares
  absence of first-order derivations of falsity. The forward construction
  imports the upstream proof of `conBoffa_of_conZF`.

## Run the checks

Use Linux x86-64 with elan and the pinned Lean toolchain, bash, curl, tar,
sha256sum and Python 3. From this directory run

```sh
./verify.sh
```

The first run downloads the checkpoint 46 source archive (about 33 MiB),
checks its SHA-256 digest, extracts the included dependencies and builds from
source. Allow several GiB of disk and time for a large first build. Lake
reuses the local checkout in `.lake/checkpoint` on subsequent runs. Use a
fresh extraction of this repository for a clean verification. The script
selects the bundled packages via a generated local Lake manifest. This
avoids relying on a mathlib binary cache. The regular Git manifest records
the upstream revisions.

The script compiles the new modules with trust level zero, prints definitions
and theorem signatures, and audits transitive axioms. It fails if any of the
four audited endpoints in the final command of Audit.lean uses a dependency
outside propext, Classical.choice and Quot.sound. Replay.lean uses Lean's
Environment.replay to recheck safe, total declarations of these modules
and their Boffa dependencies over the remaining imported library modules.
Regenerated theorems with the same name and type are checked once.
It rejects new axioms in those modules and checks that four key theorems
are absent before replay and present after it. This uses Lean's kernel again.
It is not an independent implementation of type checking.

## Reading order

1. [Bridge.lean](Bridge.lean) defines Clauses in the order D, CD, I, S, U,
   UC, UIRS. IsPair from upstream allows equal endpoints. Graph membership
   is internal ordered-pair membership after applying the external automorphism
   to the input. Four Separation calls use pure formulas. The final lemma
   shows why allowing the diagonal instance would contradict the clauses.
2. [Theory.lean](Theory.lean) gives the de Bruijn syntax, its satisfaction
   proof, model transfer and two consistency implications. The constant with
   index zero names S. The theorem `forget_name` proves equivalence with
   existentially binding the common witness at the level of satisfaction.
   Pure ZF allows arbitrary set parameters.
3. [ZFBridge.lean](ZFBridge.lean) composes the implications.
4. [Audit.lean](Audit.lean), [Replay.lean](Replay.lean) and
   [the check transcript](checks/verification.txt) document verification.
5. [The paper](paper/shift.tex) builds with `cd paper && pdflatex shift.tex`.
   The verification summary in record.tex describes this run.

## Source and attribution

The pinned dependency is [zaljohar/HANSON-PROOF, checkpoint 46](https://github.com/zaljohar/HANSON-PROOF/tree/30f028986de642740c8dc32e5e98e7b645fa2b9c),
the revision linked in *A Power-Set Shift on Scott Cardinals*, Theorem 1
and section 6. The Scott transport step follows BoffaDiagonal.lean and
the proof translation follows BoffaConsistency.lean. The dependency is
downloaded separately. The archive contains the new work and its checks.

The original uploads had the following SHA-256 digests.

```
e7082db74cde0b13fa9cb1b2363a9664a29d5d01a5f96d9b077f1c57c2042acf  boffaauto.pdf
0b4a89cc3c70a05de259cb73ea587439d51a8d3d1bc3714256cae224afcac035  ZF_F Exposition.txt
```

## Recorded run

The source build log is in checks/upstream-build.txt. Its Git/path warning
reflects using local copies of the pinned sources. All 7,610 Lean files in
the checkpoint archive were compared with the local copies and matched.
The upstream project issued one unused-variable warning at
Boffa/InternalTermExtensions.lean line 62. The project build used these
already compiled dependencies. Kernel replay then checked 10,013 distinct
entries from 270 modules. The project build, axiom audit and replay exited
successfully. To check the included sources and receipts against their
recorded digests, run `sha256sum -c checks/SHA256SUMS`.
