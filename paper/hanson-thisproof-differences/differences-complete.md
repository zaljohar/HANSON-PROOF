# Exact differences between the original and detailed proofs

I have now compared all three sources directly.

1. **The original four-page proof** — [boffa-zfc.pdf](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/paper/boffa-zfc.pdf).
2. **The revised 34-page proof** — [connf-detailed.pdf](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/paper/connf-detailed.pdf).
3. **The Lean formalization** — [HANSON-PROOF, complete branch](https://github.com/zaljohar/HANSON-PROOF/tree/complete), at [commit `644048c`](https://github.com/zaljohar/HANSON-PROOF/tree/644048c74d5437015290a4968670ee846c227e0e).

Page references in the detailed proof refer to the **second revision of 16 December 2026**. The original proof has its own four-page numbering. Both PDFs match the linked files at this commit.

## 1. Overall verdict

**The three versions follow the same fundamental mathematical proof of Boffa’s theorem.** However, they are not literally identical proofs.

I identified two genuine modifications to the model-theoretic argument, a substantial expansion of the technical justification of Lemma 2, several minor implementation differences, and an additional mathematical result concerning NF.

None of the differences I found weakens the original Scott-cardinal theorem or increases its consistency-strength assumption.

## 2. Complete comparison of the differences

The classification distinguishes the **technical difficulty of formalizing a step** from the **mathematical significance of changing that step**.

I use the following classification.

- 🟢 **Minor** — Equivalent formulation, additional detail or straightforward strengthening.
- 🟡 **Moderate** — A different mathematical argument establishing the same intermediate result.
- 🟠 **Substantial locally** — A significant alternative proof of an important intermediate result.
- 🔴 **Fundamental** — A change to the main strategy, assumptions or conclusion.

The construction of the final automorphism is the only modification I would classify as substantially different locally. Even there, the mathematical objective, hypotheses and resulting theorem remain unchanged.

| No. | Subject | Nature of difference | Original proof | Revised proof | Classification |
|---|---|---|---|---|---|
| 1 | Passage from ZF to ZFC | Explicit construction of the constructible universe and verification of Choice | Invokes Gödel's constructible universe, p. 4 | pp. 11–14 | 🟢 Minor |
| 2 | Forcing over ill-founded models | Detailed development of forcing semantics and generic quotients | States the model convention, p. 2 | pp. 6–11 | 🟢 Minor |
| 3 | Ultrafilter tree forcing | Explicit coding and inverse direction of the prefix isomorphism | Pure decision and prefix deletion, p. 1 | pp. 14–15 | 🟢 Minor |
| 4 | Compactness in Lemma 1 | Explicit ultraproduct construction and elementary submodel extraction | Invokes countable compactness, p. 1 | p. 15 | 🟡 Moderate |
| 5 | Colored graph construction | Additional rank bounds and coding details | Finite-pattern construction, p. 2 | pp. 16–17 | 🟢 Minor |
| 6 | Graph homogeneity | Explicit internal recursion and preservation of invariants | Alternating extension of partial isomorphisms, p. 2 | pp. 16–17 | 🟢 Minor |
| 7 | Finite definition codes in Lemma 2 | Linear programs replacing finite definition trees | Finite definition trees, p. 3 | pp. 13, 18–20 | 🟢 Minor |
| 8 | Parameter recovery in Lemma 2 | Explicit four-layer transitive cover | Recovery from the transitive closure, p. 3 | pp. 18–19 | 🟢 Minor |
| 9 | Symmetry argument in Lemma 2 | Explicit comparison of two generic quotients through an induced isomorphism | Comparison of compatible conditions, pp. 3–4 | pp. 20–21 | 🟡 Moderate |
| 10 | Injection and surjection | Explicit internal construction of both functions | Neighborhood and record coding, pp. 2–4 | pp. 21–22 | 🟢 Minor |
| 11 | Cantor–Bernstein argument | Same argument with internal verification | Direct and inverse images, p. 4 | p. 22 | 🟢 Minor |
| 12 | Transfer of parameter-free types | Explicit reconstruction and invariance of the copied graph | Invariance of the canonical graph name, p. 4 | p. 23 | 🟢 Minor |
| 13 | Construction of the automorphism | Single ultrapower and back-and-forth replacing successive elementary extensions | Chain of elementary extensions, p. 4 | pp. 24–25 | 🟠 Substantial locally |
| 14 | Scott-cardinal shift | Explicit transport through the elementary embedding | Definable cardinal assignment, p. 4 | p. 25 | 🟢 Minor |
| 15 | Reverse consistency implication | Syntactic translation of derivations | Forgets the automorphism, p. 4 | pp. 6, 25 | 🟢 Minor |
| 16 | Additional consequences of the automorphism | Undefinability, diagonal argument and bi-infinite cardinal orbit | Diagonal observation, p. 4 | p. 29 | 🟢 Minor |
| 17 | Derivation of Con(NF) | Additional interpretation establishing a new endpoint | Absent | pp. 25–28 | 🔴 Fundamental extension |

### Summary

| Classification           | Number |
| ------------------------ | ------ |
| 🟢 Minor                 | 13     |
| 🟡 Moderate              | 2      |
| 🟠 Substantial locally   | 1      |
| 🔴 Fundamental extension | 1      |

**Restricting the comparison to the original Boffa theorem itself** gives the following counts.

- 🟢 13 minor differences.
- 🟡 2 moderate differences.
- 🟠 1 substantial local difference.
- 🔴 **Zero fundamental differences.**

The only fundamental extension concerns the additional derivation of the consistency of NF.

## 3. The two genuine modifications to the original proof

### A. The compactness argument in Lemma 1

**Original proof, page 1**

After establishing finite agreement between a sequence and its tail, the manuscript concludes by applying countable compactness with a new constant for the sequence.

**Revised proof, page 15, and Lean**

Enumerate the parameter-free formulas and construct models

$$
W_0,W_1,W_2,\ldots
$$

such that in $W_n$ the sequence and its tail agree on the first $n$ formulas.

Then form the ultraproduct

$$
W^*=\prod_{n\in\mathbb N}W_n/\mathcal U.
$$

For each fixed formula, agreement holds on a cofinite set of indices. Łoś's theorem gives agreement on every standard formula. To extract a countable model, the proof uses the matched lists of §9.2 (pp. 24–25). Both start with the sequence alone. The left range contains the sequence and its tail and is elementary by Tarski–Vaught.

**Lean source:** [SequenceCompactness.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/SequenceCompactness.lean#L14-L54).

The ultraproduct argument supplies a concrete proof of the required compactness instance.

### B. The construction of the automorphism

**There was no mathematical problem that I could identify in Hanson's original argument for constructing the automorphism.** The advantage of the ultrapower construction is primarily its suitability for formalization in Lean.

Page 24 explains both arguments and the benefit of working in one structure.

#### 1. Hanson's original argument is mathematically sound

**Original proof, page 4**

His argument uses a standard model-theoretic technique.

Starting with a partial elementary map sending

$$
s\longmapsto s^-
$$

and fixing the graph, one constructs successive countable elementary extensions

$$
N\preccurlyeq M_0\preccurlyeq M_1
\preccurlyeq M_2\preccurlyeq\cdots.
$$

Compactness with elementary diagrams allows the partial map to be extended in both directions.

Taking the elementary union

$$
M=\bigcup_{n<\omega}M_n
$$

and the union of the partial maps produces the desired automorphism.

This is a perfectly legitimate classical model-theoretic argument.

**Revised proof, pages 24–25, and Lean**

The formalization instead constructs a single ultrapower

$$
N^*=N^{\mathbb N}/\mathcal U.
$$

Inside it, a back-and-forth construction produces two matched enumerations with a common countable elementary range containing the diagonal copy of $N$

$$
M\preccurlyeq N^*.
$$

Their correspondence induces the required automorphism of that range, satisfying

$$
j(i(s))=i(s^-),
\qquad
j(i(A))=i(A),
$$

where the elementary embedding is

$$
i:N\longrightarrow M.
$$

**Lean sources**

- [CountableAutomorphism.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/CountableAutomorphism.lean#L11-L95)
- [MembershipUltraproduct.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/MembershipUltraproduct.lean#L73-L139)
- [BackAndForth.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/BackAndForth.lean#L80-L144)

**Assessment:** This is a substantial local reworking of the proof. Both constructions establish precisely the same model-theoretic result, and neither requires the original model to possess the desired automorphism.

#### 2. Why the ultrapower approach is convenient in Lean

Formalizing Hanson's construction directly would require additional infrastructure.

| Hanson's construction                                  | Ultrapower construction            |
| ------------------------------------------------------ | ---------------------------------- |
| Successive elementary extensions                       | One ambient elementary extension   |
| Repeated applications of compactness                   | A single ultrapower construction   |
| Transport between different model domains              | One fixed ambient domain           |
| Coherence of successive embeddings                     | One diagonal embedding             |
| Elementary-chain union theorem                         | Tarski–Vaught criterion            |
| Compatibility of successive partial maps across models | Matched sequences within one model |

The ultrapower approach avoids much of the bookkeeping associated with changing underlying types and transporting structures between them in Lean.

Moreover, the formalization shares its ultraproduct machinery with the proof of Lemma 1.

#### 3. What makes the ultrapower argument work?

The crucial property is the ability to extend tuples having the same complete first-order type.

Whenever

$$
\operatorname{tp}(\bar a)=\operatorname{tp}(\bar b),
$$

for any additional element there exists a corresponding element satisfying

$$
\operatorname{tp}(x,\bar a)
=
\operatorname{tp}(y,\bar b).
$$

Lean proves this property directly through a diagonal argument in the ultrapower.

See [`MembershipUltraproduct.extend_same`](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/MembershipUltraproduct.lean#L100-L139).

The back-and-forth construction takes place in this fixed structure. Matching the two enumerations gives the automorphism of their common countable range (p. 25).

#### 4. Final assessment

| Question                                             | Answer                                                   |
| ---------------------------------------------------- | -------------------------------------------------------- |
| Was Hanson's original argument erroneous?            | **No error identified.**                                 |
| Was there a mathematical necessity to replace it?    | No.                                                      |
| Could the original argument be formalized in Lean?   | Yes.                                                     |
| Does the ultrapower approach simplify formalization? | Yes, particularly the handling of elementary extensions. |
| Does it introduce stronger consistency assumptions?  | No.                                                      |
| Does it change the mathematical conclusion?          | No.                                                      |
| Does it preserve Hanson's back-and-forth strategy?   | Yes.                                                     |

I would therefore describe this modification in the paper as follows.

> For convenience of formalization, we carry out the back-and-forth construction within a single ultrapower, whereas the original manuscript employs successive elementary extensions obtained by compactness. Both arguments establish the same model-theoretic conclusion.

**I would not characterize this modification as a correction of Hanson's proof.** It is an alternative implementation of a sound mathematical argument.

## 4. What exactly happened to Lemma 2?

The original Lemma 2 (pp. 3–4) concerns a subset of $X_u$ that belongs to the inner model $N$. Its ground-model pullback is supported by finitely many vertices.

The revised Lemma 2 (pp. 18–21) proves the statement for the trace of **any set in the inner model** on that domain. The supporting tuple is finite as computed in the ground model, even when its length is externally nonstandard.

The original manuscript already explicitly mentions all of the following.

- Finite trees of definitions.
- Formula codes and ordinal indices.
- Preservation of internally finite sequences of old objects.
- A uniform evaluation formula for internally finite codes.
- Protected generic coordinates.
- Permutations moving the remaining coordinates.
- Compatibility of a condition and its translate.

The revised proof and Lean develop these ingredients further.

| Original manuscript | Revised proof and Lean | Pages |
|---|---|---|
| Finite tree of definitions | An internally finite program extends any valid prefix and preserves all earlier values. | 13, 19 |
| Recovery of parameters | Four layers of pairs cover the transitive closure. A single row determines its vertex. | 18–19 |
| Uniform evaluation formula | The evaluation table determines the output uniquely. Invalid applications return the empty set. | 13, 19 |
| Finite generic parameters | A ground code records the instructions, a table, and the output position. A ground tuple supplies the protected row keys. | 19–20 |
| Suitable permutations | Disjoint swaps use fresh labels and fix the protected keys. | 20 |
| Compatible conditions | An induced isomorphism compares the two generic quotients. | 20–21 |

On page 20 the formula `TupleImage` applies the named vertex map coordinate by coordinate. The copied graph goes to its counterpart under the isomorphism. The whole copying function need not be fixed.

Given a condition and its translate

$$
p,\quad \pi(p),
$$

the detailed proof chooses a generic filter through a common strengthening and compares the two generic extensions associated with

$$
H
\quad\text{and}\quad
\pi^{-1}[H].
$$

Both filters contain the original condition. The induced isomorphism, together with uniqueness of evaluation, establishes the desired invariance

$$
g[Y]=Y.
$$

**Lean sources**

- [InternalGraphSeedCover.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalGraphSeedCover.lean#L187-L213)
- [InternalGroundFiniteEvaluation.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalGroundFiniteEvaluation.lean#L69-L113)
- [InternalSupportAssertion.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalSupportAssertion.lean#L66-L93)
- [InternalSupportComparison.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalSupportComparison.lean#L68-L103)
- [LemmaTwo.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/LemmaTwo.lean#L94-L128)

In particular, I would classify the elaboration of **Lemma 2 as moderate at most**, despite its considerable technical difficulty in Lean. Its central mathematical idea remains the one presented in the original manuscript.

I found no identifiable mathematical error in the original Lemma 2 that required replacing its argument. I would describe our work as supplying a rigorous and considerably more detailed justification of that lemma.

## 5. What remained mathematically unchanged?

The central combinatorial and set-theoretic construction is remarkably faithful to the original manuscript.

The following ingredients occur in all three versions.

- Ultrafilter tree-forcing idea.
- Increasing sequences and their tails.
- Ordinal bounds for the colors.
- Compatibility relation between colors.
- Colored graph construction.
- Finite-pattern extension principle.
- Generic replacement of vertices by pure sets.
- Inner model generated by the copied graph.
- Finite-support principle.
- Neighborhood injection.
- Record-decoding surjection.
- Cantor–Bernstein argument.
- Transfer of parameter-free types.

The injection and surjection in the original (pp. 2–4) and the revision (pp. 21–22) have exactly the same directions.

$$
X_{u^-}\hookrightarrow\mathcal P^N(X_u),
$$

and

$$
X_{u^-}\twoheadrightarrow\mathcal P^N(X_u).
$$

Direct image along the injection and inverse image along the surjection give injections in opposite directions. Cantor–Bernstein inside $N$ gives the bijection on page 22, equation (1).

$$
\mathcal P^N(X_{u^-})
\cong_N
\mathcal P^N\bigl(\mathcal P^N(X_u)\bigr).
$$

Page 23 transfers the type agreement while fixing the copied graph. On page 25, $i$ is the elementary embedding into the final model $M$. The chosen set is

$$
x=i\bigl(\mathcal P^N(X_s)\bigr).
$$

The image of the bijection in (1) is an internal bijection between the two sets

$$
j(x)=i\bigl(\mathcal P^N(X_{s^-})\bigr),\qquad
\mathcal P^M(x)=i\bigl(\mathcal P^N(\mathcal P^N(X_s))\bigr).
$$

The resulting Scott-cardinal conclusion is unchanged.

$$
\boxed{
j\bigl(\operatorname{Sc}^{M}(x)\bigr)
=
\operatorname{Sc}^{M}\bigl(\mathcal P^M(x)\bigr).
}
$$

[InternalCantorBernstein.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalCantorBernstein.lean#L149-L208) · [InternalPowerShift.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalPowerShift.lean#L31-L127) · [InternalTypeTransfer.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalTypeTransfer.lean#L140-L173) · [ManuscriptGraphShift.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/ManuscriptGraphShift.lean#L14-L51)

## 6. Does the revised proof agree with Lean?

**The four differences recorded in the earlier comparison have been resolved.** These concern correspondence with Lean. The 17 entries in §2 compare the revised proof with the four-page original.

| Earlier point | Revised proof and Lean | Pages |
|---|---|---|
| Conditions in names | Checked names use the top condition. Pair, collection and vertex names use all conditions. Row membership depends on the bit assigned by the condition. | 7, 9–10, 18 |
| Graph homogeneity | A ground choice function selects an admissible extension at each stage. The recursion preserves the matching invariant. | 16–17 |
| Short functions | The simultaneous decisions are proved for the copying forcing. A common extension decides a short function into a ground set or a subset of the reservoir. | 10–11, 17 |
| Passage to NF | The direct construction applies to the model of §9. The formal composition first obtains consistency of the shift theory, then uses countable completeness. This can supply a different witness. | 25–28 |

### Further checks against the second revision

The second revision also addresses the 14 points raised in the subsequent review. The numbers in this table refer to that review alone.

| Topic | Argument in the second revision | Pages |
|---|---|---|
| 1–2. Closure and Collection | Internal recursion gives the least transitive set containing the input as a subset. Least witness levels give Collection for total and partial relations. | 5 |
| 3–4. Names and induction | Separation and Replacement give least closed families. For checked equality and cone transport, induction on the first argument suffices by symmetry. | 6–8 |
| 5. Truth lemma | For implication, split on truth of the antecedent in the quotient. In the false case, a deciding condition must force its negation. | 8 |
| 6–8. Programs and reflection | Both program constructions extend an arbitrary valid prefix and preserve prior values. Partial Collection bounds counterexamples. Recursion through the least closing stages gives a reflecting limit. | 11–13 |
| 9–12. Sequences and support | Both lists start with the same singleton. The filter supplies bits externally and the quotient interprets row names. Invalid applications return the empty set. The trace uses the vertex map coordinatewise. | 15, 18–20 |
| 13–14. Consequences | The Separation sentence quantifies over every set $f$, even when $f$ is not a function. Transport of Scott equalities gives the stepwise bijections used to prove strict growth. | 29 |

[ForcingTruth.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/ForcingTruth.lean#L33-L81) · [InternalFormulaCompilation.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalFormulaCompilation.lean#L72-L165) · [InternalReflection.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalReflection.lean#L135-L246) · [InternalTermAssembly.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/InternalTermAssembly.lean#L71-L117)

## 7. The additional NF theorem

The original four-page manuscript concludes with Boffa's automorphism theorem and its equiconsistency with ZF. Section 10 of the revised proof (pp. 25–28) goes further.

Page 26 identifies the implication from the shift to NF consistency as Boffa’s criterion, as stated by Tupailo. Lemma 3 proves it directly for the internal Scott cardinals of Theorem 2.

The automorphism preserves the pure definition of Scott cardinal. Thus the shift gives

$$
\operatorname{Sc}^M(j(x))=\operatorname{Sc}^M(\mathcal P^M(x)).
$$

A common least-rank representative is internally equipotent to each set. Composing the corresponding bijections in $M$ gives

$$
b:j(x)\longrightarrow\mathcal P^M(x).
$$

On the domain $D$ of elements of $x$ as computed by $M$, the new membership relation is given by

$$
D=\{a\in |M|:a\in^M x\},\qquad a\mathrel{\varepsilon}y
\quad\Longleftrightarrow\quad
a\in^M b(j(y)).
$$

If two elements of $D$ have the same members in the new relation, their images under $b\circ j$ are equal by Extensionality in $M$. Injectivity then gives equality in $D$. For stratified Comprehension, the proof transports a value of type $n$ by $j^n$. For membership between types $n$ and $n+1$, the translated atom uses the internal graph $j^n(b)$ (pp. 26–27). In the example on page 28, applying $j^{-1}$ to the separated subset returns it to the original domain. Applying $b^{-1}$ and then $j^{-1}$ gives the comprehension witness.

With $T_{\mathrm B}$ denoting the expanded shift theory, page 28 gives

$$
\boxed{
\operatorname{Con}(\mathrm{ZF})
\Longrightarrow \operatorname{Con}(T_{\mathrm B}) \Longrightarrow
\operatorname{Con}(\mathrm{NF}).
}
$$

[NewFoundations.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/NewFoundations.lean#L217-L315) · [BoffaConsistency.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/BoffaConsistency.lean#L59-L77)

This is a **substantial additional mathematical result** relative to the original manuscript. It plays no role in establishing the preceding Scott-cardinal shift.

### Further consequences of the shift

The original ends with a diagonal observation (p. 4). The revision (p. 29) gives a closed Separation sentence in the expanded language and derives its negation. It also proves that the graph of the automorphism on the chosen set cannot be defined by a pure membership formula with parameters.

The same page proves strict growth along the Scott-cardinal orbit for external natural and integer indices. Each adjacent comparison uses an internal bijection between the power set of one representative and the next representative. The orbit uses one model and one automorphism.

[BoffaDiagonal.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/BoffaDiagonal.lean#L68-L110) · [BoffaGraphUndefinability.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/BoffaGraphUndefinability.lean#L41-L72) · [BoffaScottOrbit.lean](https://github.com/zaljohar/HANSON-PROOF/blob/644048c74d5437015290a4968670ee846c227e0e/Boffa/BoffaScottOrbit.lean#L182-L253)

## 8. My final assessment

| Question | Verdict |
|---|---|
| Is the fundamental proof the same? | **Yes.** |
| Is it literally the same proof throughout? | No. |
| Was the original graph construction changed? | No. |
| Was the fundamental finite-support argument changed? | No. |
| Was Lemma 2 substantially elaborated? | **Yes.** |
| Did I identify an actual mathematical error in the original Lemma 2? | No. |
| Were two model-theoretic arguments modified? | **Yes.** |
| Does the detailed draft incorporate both modifications? | **Yes.** |
| Does the revised draft follow the Lean arguments examined here? | **Yes.** See §6. |
| Was the consistency-strength assumption increased? | No. |
| Was the NF conclusion added? | **Yes.** |

For purposes of academic attribution, I would describe the relationship as follows.

> The present proof is a detailed elaboration and Lean 4 formalization of the argument communicated by James E. Hanson. It retains the original forcing, combinatorial and finite-support constructions, supplies explicit justifications of the internally coded arguments, implements the compactness step through an ultraproduct, and replaces the final elementary-chain construction by a back-and-forth argument within a single ultrapower. It further derives the relative consistency of New Foundations by proving Boffa’s criterion as stated by Tupailo.

The verification record occupies pages 30–32 of the revised draft. The bibliography is on pages 33–34. The revision cites Lean snapshot `22a8175`. The [changes through 644048c](https://github.com/zaljohar/HANSON-PROOF/compare/22a817510963f388fee214f7ab9d5910973eb427...644048c74d5437015290a4968670ee846c227e0e) affect the papers only. The Lean source is unchanged.

This assessment compares the proofs and the Lean source at the cited commit. It does not certify a line-by-line equivalence between prose and Lean. I did not rerun the kernel verification or the five locks during this comparison.
