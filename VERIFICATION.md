# Formal verification and further mathematical corroboration

The original four-page LLM-generated argument communicated to me by James E. Hanson has been developed into a detailed, self-contained proof and formalized end-to-end in Lean 4. The formalization preserves the original mathematical strategy, supplies omitted technical justifications, particularly in the finite-support argument of Lemma 2, and employs an alternative ultrapower construction of the automorphism for convenience of formalization. It additionally establishes the corollary

$$
\mathrm{Con}(\mathrm{ZF})\Longrightarrow\mathrm{Con}(\mathrm{NF}).
$$

The formalization has undergone extensive computational, mathematical and adversarial verification.

## 1. Lean kernel verification — 🟢 PASS

All 336 project modules successfully compiled under Lean 4.36.0 at `--trust=0`, with no proof holes or additional axioms beyond the three standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.

## 2. Five verification locks — 🟢 ALL PASSED

| Lock | Verification | Result |
|---|---|---|
| 1 | Exact comparison of all 15 frozen mathematical statements | 🟢 PASS |
| 2 | Lean default and paranoid kernels | 🟢 PASS |
| 3 | Con-leche | 🟢 PASS |
| 4 | Con-ron | 🟢 PASS |
| 5 | NanoDa and Lean4Lean | 🟢 PASS |

All six unmodified checkers accepted both the statement comparison and the complete project export encompassing **21,783 names**, including dependencies.

## 3. Seven semantic audits — 🟢 ALL PASSED

| Audit | Subject | Result |
|---|---|---|
| D1 | Language Fidelity | 🟢 PASS |
| D2 | Axiom Fidelity | 🟢 PASS |
| D3 | Full Axiom Schemes | 🟢 PASS |
| D4 | One Model and One External Automorphism | 🟢 PASS |
| D5 | Internal Induction and Recursion | 🟢 PASS |
| D6 | Axioms and Transitive Dependencies | 🟢 PASS |
| D7 | Syntactic Relative Consistency | 🟢 PASS |

Additional adversarial tests successfully rejected ten deliberately altered mathematical statements.

## 4. Exhaustive cross-AI mathematical examination — 🟢 PASS

Claude Code conducted a separate, exhaustive, unsampled, line-by-line mathematical examination of the original Lean 4.19.0 forward proof of Boffa's conjecture.

| Material examined | Coverage | Result |
|---|---|---|
| Relevant modules | 265/265 | 🟢 100% |
| Source declarations | 4,713/4,713 | 🟢 100% |
| Proof bodies | 4,434/4,434 | 🟢 100% |
| Mathematical source lines | 35,669/35,669 | 🟢 100% |
| Compiler-generated declarations in scope | 2,726/2,726 | 🟢 100% |
| Substantive mathematical obligations | 289/289 | 🟢 100% |

The examination reported **no mathematical error, hidden hypothesis, circular argument or semantic discrepancy affecting the theorem**, satisfying all sixteen of its predefined acceptance criteria.

## 5. Comparison with previously documented verification failures

The following table compares the verification safeguards employed here with three documented examples illustrating limitations of machine verification.

| Verification | [Collatz](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/) | [Goldbach](https://www.preprints.org/manuscript/202612.0461) | [Erdős 480](https://github.com/google-deepmind/formal-conjectures/issues/1282) | Hanson–Boffa |
|---|---|---|---|---|
| Lean kernel acceptance | 🟢 | 🟢 | 🟢 | 🟢 |
| All six checker configurations | — | 🟢 | — | 🟢 |
| Fifteen frozen statement comparisons | — | — | — | 🟢 |
| Seven semantic audits | — | — | — | 🟢 |
| Exhaustive cross-AI mathematical examination | — | — | — | 🟢 |
| Identified defect | Kernel bugs | Deliberately weakened statement | Incorrect formalization | None identified |

A dash indicates that comparable verification was not documented in the cited reports. The Goldbach example was a deliberate adversarial experiment.

## 6. Further mathematical corroboration

What I find particularly interesting is that substantially related mathematical machinery has subsequently achieved successful results through three different constructions, each subjected to extensive formal verification.

| Construction | Mathematical achievement | Verification |
|---|---|---|
| [Hanson–Boffa](https://github.com/zaljohar/HANSON-PROOF) | A cardinal-shifting automorphism of a model of ZF | 🟢 PASS |
| [Tangled Type Theory](https://github.com/zaljohar/TTT) | A model of TTT yielding a model of NF | 🟢 PASS |
| [Direct ZF_F construction](https://github.com/zaljohar/ZF_F) | A model satisfying the seven external F axioms | 🟢 PASS |

The subsequent [ZC development](https://github.com/zaljohar/ZF_F/tree/zc-sandbox-audit/ZC-Sandbox) explicitly establishes

$$
\mathrm{ZC}\vdash\mathrm{Con}(\mathrm{NF}).
$$

**The TTT and ZC-to-NF developments have themselves passed the same five-lock verification framework, all six kernel checks, seven construction-specific semantic audits and additional adversarial tests.** The exhaustive Claude examination described above remains specific to the original Hanson–Boffa forward proof.

The corresponding successful verification runs are available below.

- 🟢 [Hanson–Boffa verification](https://github.com/zaljohar/HANSON-PROOF/actions/runs/50453304006)
- 🟢 [TTT verification](https://github.com/zaljohar/TTT/actions/runs/50393955128)
- 🟢 [Direct ZF_F verification](https://github.com/zaljohar/ZF_F/actions/runs/50395023899)
- 🟢 [ZC-to-NF verification](https://github.com/zaljohar/ZF_F/actions/runs/50395023827)
- 🟢 [Additional NF encoding audit](https://github.com/zaljohar/ZF_F/actions/runs/50395023828)

These developments share fundamental mathematical techniques involving colored graphs, finite supports, symmetry, equivariance and model-theoretic transfer.

Particularly interesting is that the direct ZF_F construction dispenses with both the global Boffa automorphism and tangled type theory.

Their successful adaptation to substantially different mathematical requirements, accompanied by comparable levels of rigorous formal verification, provides two complementary forms of corroboration — **convergence upon the consistency of NF and robustness of the underlying mathematical method**.

Although their shared mathematical and computational machinery limits their independence, I regard their collective success as additional evidence supporting the original construction.

## 7. Overall assessment — 🟢 PASS

The cumulative verification and mathematical corroboration provide exceptionally strong grounds for confidence in these results. No specific unresolved mathematical defect has been identified.

I am unaware of a documented mathematical proof that has undergone a comparable combination of multi-kernel verification, extensive semantic auditing and exhaustive cross-AI mathematical examination and has subsequently been established as fundamentally defective.

This observation supplies no statistically calibrated probability of correctness. The semantic examinations were AI-assisted, and independent human mathematical refereeing remains desirable.

## Proofs and verification records

- [Original four-page proof](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/boffa-zfc.pdf)
- [Concise audited proof of Boffa's conjecture](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/FINAL-DRAFTS-AUDITED/boffa-zf-concise.pdf)
- [Final audited 36-page mathematical proof](https://github.com/zaljohar/HANSON-PROOF/blob/main/paper/FINAL-DRAFTS-AUDITED/connf-detailed-audited.pdf)
- [Original complete Lean formalization](https://github.com/zaljohar/HANSON-PROOF/tree/complete)
- [Lean 4.36.0 formalization](https://github.com/zaljohar/HANSON-PROOF/tree/lean-4.36-paranoid)
- [Machine-verification evidence and logs](https://github.com/zaljohar/HANSON-PROOF/tree/lean-4.36-paranoid/evidence)

*This update was drafted with the assistance of ChatGPT-Codex. The additional cross-AI mathematical examination was conducted using Claude Code.*

**MathOverflow:** [question](https://mathoverflow.net/q/516329/95347) · [comment](https://mathoverflow.net/questions/516329/can-we-have-an-external-automorphism-that-sends-the-cardinality-of-a-set-to-the?noredirect=1#comment1356788_516329)
