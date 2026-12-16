I have now compared all three versions in detail:

- **H** — `hanson-boffa-two-berkeley.pdf`, the original 12-page manuscript.
- **B** — `Boffa-Two-Berkeley.pdf`, the expanded 41-page manuscript.
- **L** — The actual Lean formalization in the [berkeley branch](https://github.com/zaljohar/HANSON-PROOF/tree/berkeley/Berkeley-Five).

I also checked the dependency graph of `Berkeley.consistency` and confirmed that the current branch contains the same mathematical proofs as the revision cited in the expanded manuscript.

# 1. Overall verdict

**The two manuscripts prove the same theorem using the same fundamental mathematical construction. However, their proofs are not identical in every intermediate argument.**

I identified **three substantial local changes to the proofs of intermediate results**, together with several smaller mathematical variations.

None of the differences I found changes the large-cardinal assumptions, the consistency strength, or the final conclusion.

The expanded manuscript is particularly faithful to the Lean implementation.

# 2. Complete comparison of the differences

I use the following classification:

- 🟢 **Minor** — Equivalent formulation, additional detail or straightforward strengthening.
- 🟡 **Moderate** — A different mathematical argument establishing the same intermediate result.
- 🟠 **Substantial locally** — A significant alternative proof of an important intermediate result.
- 🔴 **Fundamental** — A change to the main strategy, assumptions or conclusion.

| No. | Mathematical component | Original H | Expanded B and Lean L | Significance |
|---|---|---|---|---|
| 1 | Main theorem | Existence of the shifting automorphism | Additionally expresses the result as syntactic relative consistency | 🟢 Minor |
| 2 | Logical foundations | Short Henkin completeness argument | Explicit proof calculus, syntax, satisfaction and completeness | 🟢 Minor |
| 3 | Automorphism construction | Successive extensions of partial elementary maps | Two synchronized rows with an explicit enumeration schedule | 🟡 Moderate |
| 4 | Smaller Berkeley cardinal | Finite colorings | All colorings into the model's \(\omega\) | 🟢 Strengthening |
| 5 | Larger Berkeley cardinal | Derived ultrafilter | Same ultrafilter with additional properties explicitly established | 🟢 Minor |
| 6 | Rank bounds | Short cardinal arithmetic argument | Detailed internal ordinal and cardinal calculations | 🟢 Minor |
| 7 | Homogeneous graph | Stagewise graph construction | Same construction with fully specified coding | 🟢 Minor |
| 8 | Encoding and decoding | Informal description of finite records | Explicit tables and definable relations | 🟢 Minor |
| 9 | Tensor ultrafilters | Direct argument using \(3^D\) | Intermediate argument using \(\mathcal P(D)\) | 🟡 Moderate |
| 10 | Tree forcing | Trees of continuations | Trees containing the stem and its prefixes | 🟢 Equivalent |
| 11 | Tree thinning | Backward marking separately for every level | Iterated color propagation and simultaneous pruning | 🟡 Moderate |
| 12 | Amalgamation | Interleaving compatible orders | Explicit deterministic merging of orders | 🟢 Minor |
| 13 | Atomic forcing | Boolean-valued recursion on ranks | Greatest fixed-point construction | 🟠 Substantial locally |
| 14 | Verification of ZF | Separate constructions and rank bounds | Invariant bounds, bounded comprehension and Collection | 🟠 Substantial locally |
| 15 | Supported pullback lemma | Intermediate projected generic extension | Direct simultaneous decision in the ground model | 🟠 Substantial locally |
| 16 | Transfer of coding maps | Reinterpret coding rules in the symmetric model | Transfer invariant incidence relations | 🟡 Moderate |
| 17 | Preservation of sequences | Establishes equality of the sequence families first | Uses only the original family, proving equality separately | 🟢 Minor |
| 18 | Cantor–Bernstein | Union of finite iterates | Intersection of closed supersets | 🟢 Equivalent |
| 19 | Externality of the automorphism | Diagonal contradiction | Additionally proves the negation of a specific Separation sentence | 🟢 Strengthening |

**I found no fundamental difference in category 🔴.**

# 3. The three most substantial differences

These deserve particular attention because they show that the Lean formalization contains genuine alternative mathematical arguments.

## Difference 1. The definition of atomic forcing

**Original manuscript:** Appendix A, pages 9–11.

**Expanded manuscript:** Sections 7.2–7.4, pages 24–27.

### Original approach

The original manuscript constructs a complete Boolean algebra of regular sets of forcing conditions.

It defines the Boolean values of equality and membership recursively:

\[
\llbracket \sigma\in\tau\rrbracket
=
\bigvee_{(\rho,p)\in\tau}
\left(b_p\wedge
\llbracket\sigma=\rho\rrbracket\right).
\]

Equality is then obtained through mutual inclusion.

The proof establishes the necessary properties by induction on the ranks of names.

### Lean and expanded manuscript approach

The formalization takes a different route.

It defines a monotone operator \(\Phi\) on relations between names and forcing conditions, and defines forced equality using relations satisfying

\[
R\subseteq\Phi(R).
\]

It then proves that the resulting relation is the greatest solution of

\[
E^*=\Phi(E^*).
\]

Transitivity is established using composition of relations.

Relevant Lean files:

- [InternalAtomicForcing.lean](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/InternalAtomicForcing.lean#L26)
- [InternalSetNameForcing.lean](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/InternalSetNameForcing.lean#L75)

### Assessment

🟠 **This is a substantial difference in proof technique.**

Both approaches establish the required forcing semantics. The fixed-point approach is particularly convenient when the ground model may be externally ill-founded.

It introduces no additional consistency hypothesis.

The original manuscript also explicitly recognizes the possible external ill-foundedness of the ground model, so this difference should not be interpreted as evidence that the original argument is defective.

---

## Difference 2. Proving that the symmetric extension satisfies ZF

**Original manuscript:** Appendix A, pages 11–12.

**Expanded manuscript:** Sections 7.5–7.6, pages 27–29.

### Original approach

The manuscript verifies the ZF axioms individually.

For Replacement, it takes the least possible rank of a witnessing name and uses ground-model Replacement to obtain a common ordinal bound.

It then collects the names below that bound.

### Lean and expanded manuscript approach

The formalization develops a more general mechanism.

It establishes:

1. Invariant bounding sets of names.
2. A bounded comprehension theorem.
3. A ground-model partial Collection theorem.
4. Collection in the symmetric extension.
5. Replacement as a consequence of Collection and Separation.

For instance, a ground set \(B\) of names is enlarged to an invariant set of the form

\[
C=B\cup\{\pi a:a\in B,\ \pi\in\Gamma\},
\]

where the action is restricted to name codes.

This permits the construction of symmetric names through uniform bounds.

Relevant Lean code:

- [Bounded comprehension](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleySymmetric.lean#L701)
- [Collection](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleySymmetric.lean#L858)
- [Verification of ZF](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleySymmetric.lean#L887)

### Assessment

🟠 **A substantial alternative derivation of the symmetric extension theorem.**

The argument establishes the same required conclusion:

\[
N\models\mathrm{ZF}.
\]

Importantly, the Collection principle used here is derived from ZF. It is not an additional assumption, and the argument does not require the Axiom of Choice inside the symmetric model.

---

## Difference 3. The supported pullback lemma

**This is arguably the most important difference between the two proofs.**

**Original manuscript:** Lemma 8, pages 7–8, with Appendix A, page 12.

**Expanded manuscript:** Lemma 24, pages 32–34.

Both proofs must establish that whenever

\[
Z\in N,\qquad Z\subseteq X_s,
\]

its pullback

\[
Y=\{x\in X_s^0:\widehat{x}\in Z\}
\]

belongs to the ground model \(W\) and has finite vertex support.

### Original approach

The original manuscript introduces a projected generic filter \(H_b\) and sets \(E_x\) of positive projections.

It establishes

\[
x\in Y\iff H_b\cap E_x\ne\varnothing.
\]

Consequently,

\[
Y\in W[H_b].
\]

It then invokes the result that the finite-coordinate forcing adds no subsets of \(D\), obtaining

\[
Y\in W.
\]

Finally, it uses the full generic extension and the truth lemma to establish finite support.

The route is therefore

\[
Y\in W[H_b]
\quad\Longrightarrow\quad
Y\in W
\quad\Longrightarrow\quad
Y\text{ has finite support}.
\]

### Lean and expanded manuscript approach

The Lean proof retains the positive projection sets but introduces a regular projected test:

\[
\Phi_x(q)
\iff
\forall p\,
\bigl(
p\text{ active}\land\pi_b(p)\leq q
\Longrightarrow M_x(p)
\bigr),
\]

where \(M_x(p)\) means that \(p\) forces the relevant membership assertion.

It proves that:

1. The projected tests are regular.
2. The tests are preserved under appropriate coordinate displacements.
3. All the relevant tests can be decided simultaneously.
4. One condition \(p\) in the generic filter provides all the required answers.

The pullback is consequently constructed directly in the ground model by Separation:

\[
Y=\{x\in X_s^0:M_x(p)\}.
\]

The displacement argument then establishes finite support directly.

Relevant Lean code:

- [Projected membership tests](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleySupport.lean#L81)
- [Simultaneous decisions](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleySupport.lean#L297)
- [Ground pullback](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleySupport.lean#L475)
- [The positive projection sets](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyWPositive.lean#L79)

### Assessment

🟠 **This is a genuine and significant mathematical variation.**

The Lean proof avoids the need to pass through the auxiliary universe \(W[H_b]\) to establish ground-model membership.

It establishes the same result through a more direct argument involving projected forcing tests.

This is the clearest example where the formalization develops an alternative proof of a central lemma from the original manuscript.

# 4. The moderately significant differences

## A. Construction of the automorphism

**H:** Page 2.  
**B:** Pages 7–8.

The original manuscript repeatedly extends a partial elementary map, alternately enlarging its domain and range.

The formalization maintains two finite rows of elements having the same type and explicitly schedules every element of every stage using a pairing function.

It then constructs the limit model using eventual equality of labels.

[Lean implementation](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyDiagramStages.lean#L44)

**Judgment:** The same back-and-forth principle, implemented through a different organization of the elementary chain.

## B. Tensor ultrafilters

**H:** Pages 5–6.  
**B:** Pages 18–20.

The original manuscript proves homogeneity directly for functions taking values in

\[
3^D.
\]

The expanded proof first establishes homogeneity for functions taking values in

\[
\mathcal P(D).
\]

It then observes that a function \(f:D\to3\) is completely determined by the two subsets

\[
f^{-1}(\{1\}),\qquad f^{-1}(\{2\}).
\]

This recovers the required three-valued homogeneity.

[Lean implementation](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyThreeDecision.lean#L84)

**Judgment:** An alternative intermediate argument with the same mathematical strength.

## C. Tree thinning

**H:** Lemma 6, page 6.  
**B:** Lemmas 15–16, pages 20–21.

The original manuscript selects a dominant color at each level, marks suitable nodes backwards, and intersects the resulting trees.

The expanded proof instead recursively propagates the colors:

\[
F_{n+1}(z)
=
\text{the unique dominant value of }
F_n(z^\frown v).
\]

It then intersects the countably many sets of acceptable successors at each node before pruning the tree.

[Lean implementation](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyThinning.lean#L431)

**Judgment:** A mathematically meaningful variation of the same homogenization argument. Both rely on the same ultrafilter properties.

## D. Transferring the coding maps into the symmetric model

**H:** Pages 8–9.  
**B:** Proposition 1, page 34.

The original manuscript interprets the encoding and decoding rules inside the symmetric model using the copied graph.

The formalization constructs the ground incidence relation

\[
C_F=\{(y,x):x\in F(y)\},
\]

transfers that relation into the symmetric model through an invariant name, and then obtains the desired function by taking sections.

[Lean implementation](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyWIncidence.lean#L65)

**Judgment:** A different justification for the existence of the same two coding maps in \(N\).

# 5. Two interesting minor mathematical differences

### The coloring lemma is slightly stronger

The original Lemma 2 establishes the monochromatic tail-pair property for every finite coloring.

The expanded Lemma 7 and Lean establish it for every internal function

\[
h:S\to\omega.
\]

This follows by choosing the critical point of the smaller embedding above \(\omega\).

[Lean theorem `smaller_level`](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyVSmaller.lean#L159)

This is a genuine strengthening of the intermediate statement. The final proof only requires the finite-color case.

### Cantor–Bernstein is proved differently

The original manuscript on page 9 constructs

\[
C=\bigcup_{n<\omega}(g\circ f)^n[A\setminus g[B]].
\]

The expanded manuscript on page 35 and Lean construct

\[
C=
\bigcap\left\{
D\subseteq A:
A\setminus g[B]\subseteq D
\land g[f[D]]\subseteq D
\right\}.
\]

[Lean implementation](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/InternalCantorBernstein.lean#L93)

These definitions give exactly the same set by induction and minimality.

There is no difference in mathematical strength whatsoever.

# 6. Does the expanded manuscript faithfully follow the repository?

**Yes, to a high degree of mathematical fidelity.**

I checked all 58 declaration links in the expanded manuscript's index on page 38 against the Lean declaration locations.

I also traversed the exported dependency graph starting from `Berkeley.consistency`.

| Check | Finding |
|---|---|
| Indexed Lean declarations | 58 |
| Correctly linked declarations | 58 |
| Indexed declarations in the final dependency chain | 45 |
| Separately verified supporting declarations | 13 |
| Smaller Berkeley embedding used | Yes |
| Larger Berkeley embedding used | Yes |
| Actual construction theorem used | Yes |
| Earlier forward proof from Con(ZF) used | No |
| Object-language Axiom of Choice required | No |
| Dependency on `sorryAx` | None |

There is one important distinction concerning the 13 separately verified declarations. The expanded manuscript presents some results for completeness that the final Lean theorem does not require as separately named lemmas.

Examples include:

- The general graph pattern theorem.
- Equality of the original and extended sequence families.
- The full indexing map.
- The projected generic theorem.
- The separately packaged version of Lemma 8.

The formal proof uses the necessary underlying results directly. This explains why these declarations appear outside the final dependency chain.

The expanded manuscript correctly identifies this distinction on pages 38–39.

The final theorem can be inspected directly in [BerkeleyConstruction.lean, lines 55–82](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/Boffa/BerkeleyConstruction.lean#L55-L82).

# 7. Are any additional assumptions introduced?

I found none.

All three versions establish the same relative consistency implication:

\[
\boxed{
\operatorname{Con}(\mathrm{ZF}+
\text{two Berkeley cardinals})
\Longrightarrow
\operatorname{Con}(\mathrm{Boffa})
}
\]

They all retain:

- The same two Berkeley cardinals.
- The same roles for the smaller and larger cardinals.
- The same colored graph construction.
- The same fundamental symmetric forcing construction.
- The same power-cardinal assignment.
- The same external automorphism requirement.
- Separation and Replacement restricted to the pure membership language.

The Lean implementation uses the standard metatheoretic principles `propext`, `Classical.choice` and `Quot.sound`. These do not impose the Axiom of Choice on the constructed models.

I reviewed the source and existing verification and dependency artifacts for this comparison. I did not rerun the five independent checkers during this review.

# 8. Final mathematical assessment

My assessment is that the repository contains **a faithful formalization of the original proof strategy, incorporating several independently developed alternative arguments for intermediate lemmas.**

I would distinguish three claims:

| Claim | Assessment |
|---|---|
| The two proofs establish exactly the same main theorem. | **Yes** |
| The two proofs use the same essential mathematical construction. | **Yes** |
| Every intermediate argument is identical to the original manuscript. | **No** |
| The differences require stronger assumptions. | **No** |
| The differences constitute an essentially new proof of the main theorem. | **No** |
| The expanded manuscript faithfully represents the Lean proof. | **Yes** |

For publication purposes, I would recommend describing the relationship as follows:

> The proof follows the two-Berkeley-cardinal construction of the original manuscript, with alternative derivations of several intermediate results, particularly the atomic forcing relation, the verification of ZF in the symmetric extension, and the supported pullback lemma. The resulting argument has been formalized in Lean 4.

That would accurately acknowledge both the original mathematical contribution and the genuine technical developments made during formalization.

---

**I found no evidence that any of the three substantial changes was necessary to repair a gap in Hanson's original proof.** They appear to have been motivated by the requirements and convenience of Lean formalization.

I checked the repository's development notes and the provenance of the relevant Lean modules.

| Change | Reason for the alternative approach | Gap in the original? |
|---|---|---|
| Atomic forcing through greatest fixed points | Reuses existing verified forcing machinery and avoids complicated recursion over internally defined ranks. | None identified |
| Verification of ZF through bounded comprehension and Collection | Provides a uniform, reusable mechanism for verifying several axioms. | None identified |
| Direct supported pullback argument | Avoids constructing and verifying an additional intermediate generic extension inside Lean. | None identified |

### 1. Atomic forcing

Hanson's rank-recursion argument is mathematically legitimate because the recursion takes place **inside the ground model**. His manuscript explicitly addresses external ill-foundedness on page 11.

The fixed-point alternative is convenient for formalization. I also confirmed that the relevant Lean machinery already existed in the earlier repository and was reused unchanged.

### 2. Verification of ZF

Hanson uses least-rank witnesses to establish Replacement. This is a standard mathematical technique.

The Lean proof instead develops a general Collection argument that can be reused across multiple constructions. This makes the formal development more modular.

### 3. Supported pullback lemma

This is the clearest case of a formalization-driven change.

The repository's [README](https://github.com/zaljohar/HANSON-PROOF/blob/berkeley/Berkeley-Five/README.md#representation-choices) explicitly explains that the direct argument avoids constructing a second universe of names solely to represent the intermediate extension.

There is no indication that Hanson's intermediate-extension argument was considered incorrect.

### My final assessment

The changes are **substantial in technique but conservative in mathematical content**.

I would therefore describe the relationship as follows:

> The formalization follows the original mathematical proof, with alternative derivations of certain intermediate lemmas adopted to facilitate machine verification.

One qualification is important. Lean certifies the alternative arguments actually formalized. It does not independently certify every argument in the original manuscript verbatim. My mathematical review found no gap in those three original arguments, but that is distinct from machine verification of them individually.
