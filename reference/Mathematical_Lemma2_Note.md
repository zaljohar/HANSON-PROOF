# Lemma 2: ground pullbacks and finite supports

## Status and scope

Date: 13 December 2026.

This note supplies a complete mathematical proof of Lemma 2 in the supplied manuscript *A Power-Set Shift on Scott Cardinals: Boffa's Question and the Consistency of ZF*, pp. 3–4. It expands the finite-definition argument in that manuscript. It uses the manuscript's existing assumptions, including its explicit convention that finiteness and recursion are internal to the ground model. It does not assume that the ground model is transitive, well-founded, or omega-standard.

This is a mathematical proof. The lemma and the complete manuscript have not been Lean kernel-certified in this note; the five independent verification locks and the seven full-project semantic audits are not claimed to pass.

Source manuscript SHA-256: `12d1fcfbb17f4b5b61120af32ed00ce1932d234bf33f491f18f2033ef80fbb66`.

## 1. Setting and exact statement

Let W be the countable model of ZFC used in the manuscript. Its graph has vertex set I, adjacency relation, and coloring, and G is its set of color-preserving graph automorphisms. Work with the manuscript's forcing

\[
D=V_{\omega^2}^{W},\qquad
\kappa=(|D|^+)^{W},\qquad
\mathbb P=\operatorname{Fn}_{<\kappa}(I\times\kappa\times\kappa,2)^W.
\]

The order is reverse inclusion. Let K be W-generic and let Q=W[K]. For a possibly ill-founded W, Q denotes the quotient structure of names using equality forced by a condition in K. We identify W with its canonical check-name copy in Q. All subsequent set notation is interpreted in the relevant models.

In Q put

\[
r_{x,i}=\{\xi<\kappa:(\bigcup K)(x,i,\xi)=1\},
\qquad
A_x=\{r_{x,i}:i<\kappa\}.
\]

Let A code the copied vertex set, edge relation, and coloring, with the original colors retained. A fixed usual finite tuple code can be used for this triple. The sets r_{x,i} are pairwise distinct, so different A_x are disjoint. Let f(x)=A_x be the copying map, which is available in Q. Extend f coordinatewise to finite tuples and denote the result by a hat.

Use exactly the hierarchy in the manuscript:

\[
L_0(A)=\operatorname{TC}(\{A\}),\quad
L_{\alpha+1}(A)=\operatorname{Def}(L_\alpha(A)),\quad
L_\lambda(A)=\bigcup_{\alpha<\lambda}L_\alpha(A),
\qquad N=L^Q(A).
\]

For u in the ground sequence set, let X_u^0=U_u^{<\omega,W}. The construction gives X_u^0 subset D, and G preserves this set. Write X_u for its copied set of tuples.

**Lemma 2.** If Z belongs to N and Z is a subset of X_u, then

\[
Y=\{\bar x\in X_u^0:\widehat{\bar x}\in Z\}
\]

is a ground set, and there is c in (I^{<omega})^W such that

\[
W\models\forall g\in G\;
\bigl[(\forall j\in\operatorname{dom}(c))\ g(c(j))=c(j)
\ \Longrightarrow\ g[Y]=Y\bigr].
\]

Here g acts coordinatewise on tuples. The support c is finite in W. This is the meaning already specified on p. 2 of the manuscript; no assertion of external finiteness is needed.

## 2. Preservation of short sequences

We first record a consequence of the forcing that will be used twice.

**Preservation claim.** If T is any ground set and lambda is a ground ordinal below kappa, then Q has no new functions from lambda into T.

There is no bound on the cardinality of T in this claim. The bound is on the length of the sequence.

**Proof.** Work internally in W. The cardinal kappa is regular, and a decreasing sequence of conditions of length below kappa has a lower bound given by its union. Suppose p forces that a name h is a function from check(lambda) into check(T). Starting below p, construct a decreasing sequence of conditions which successively decides h(alpha), for alpha below lambda. Take lower bounds at limit stages and at the end. The final condition forces h to equal a ground function. Thus conditions deciding the entire function form a dense set below p. Genericity gives the conclusion. All the recursion and density assertions are internal theorems of W. QED.

Taking a ground enumeration of D of length |D|<kappa and deciding characteristic functions gives

\[
\mathcal P(D)^Q=\mathcal P(D)^W.
\tag{1}
\]

In particular, Y is a subset of D in Q, and therefore

\[
Y\in W.
\tag{2}
\]

The same preservation claim applies to every n in omega^W, including an externally nonstandard n, since W satisfies n<kappa.

## 3. A uniform finite-evaluation claim

The essential missing detail is the following.

**Finite-evaluation claim.** For every z in L^Q(A), there are a code t in W and a tuple

\[
b=((x_0,i_0),\ldots,(x_{m-1},i_{m-1}))
\in(I\times\kappa)^{<\omega,W}
\]

such that z is the unique value specified by

\[
\operatorname{Eval}
\bigl(A,t,(r_{x_0,i_0},\ldots,r_{x_{m-1},i_{m-1}}),z\bigr).
\tag{3}
\]

Eval is one fixed standard first-order formula. The tuple length, tree code, and formula codes inside t may be nonstandard from the external point of view.

### 3.1 Fixed parameter sets and the initial level

The proof of this claim is an internal ZFC proof in Q. To keep its induction predicate first-order, fix one old set C containing all old constituents of the copied graph code and all ordinals below kappa. For the stated coding, C=D union kappa suffices. A larger fixed old rank may be used as well; its size need not be below kappa.

Let V_A be the copied vertex set, a fixed projection of A, and let

\[
R=\bigcup V_A=\{r_{x,i}:(x,i)\in I\times\kappa\}.
\]

Thus C and R are actual set parameters in Q. The definition of a term never refers to an undefined external class of all ground objects.

Allow leaves for A, for members of C, and for members of R. Allow the fixed operations used for finite set and ordered-tuple coding and their projections. Also allow the operation

\[
\operatorname{vertex}_A(r)
=\text{the unique }v\in V_A\text{ with }r\in v
\]

when there is a unique such v, and give it value emptyset otherwise.

Every element of TC({A}) can be formed by a finite term using these operations. Indeed, the copied vertex set and the two copied relations are projections of A. Their elements and the components of their finite codes are formed from copied vertices and old colors. A copied vertex A_x is recovered as vertex_A(r_{x,0}); an individual generic r_{x,i} is an allowed leaf; its elements and their descendants are old ordinals below kappa. The descendants of old colors belong to the transitive old set D. The finite wrappers used to encode A itself are covered by the fixed tuple operations. This exhausts the transitive closure of the particular graph code.

### 3.2 Uniform operations for definable subsets

The relation M=L_alpha(A) is uniformly first-order definable. Satisfaction for a set structure is also uniformly first-order definable. Use one standard formula Sat for this set-satisfaction relation.

For an ordinal alpha and an internal formula code e define the total operation

\[
F^A_{\alpha,e}(p_0,\ldots,p_{k-1})
=\{x\in L_\alpha(A):
\operatorname{Sat}(L_\alpha(A),e,(x,p_0,\ldots,p_{k-1}))\}.
\tag{4}
\]

This displayed value applies when e is a suitable formula code and the parameters belong to the indicated level. Give invalid inputs value emptyset.

A term is now an internally finite rooted tree with the leaves and fixed operations just specified, and with additional nodes labeled by (alpha,e) applying (4) to their child values.

There is one standard formula Eval(A,t,rvec,z): it asserts that a function assigning sets to the finitely many nodes obeys all the indicated local rules, has generic-leaf values supplied by rvec, and has root value z. Internal finite well-founded recursion proves existence and uniqueness of the evaluation for a well-formed term. All operations are uniformly functional.

The formula e is data passed to Sat. Neither Sat nor Eval is an externally varying nonstandard formula. No truth predicate for the entire universe is used: every satisfaction operation is for the set structure L_alpha(A).

### 3.3 Internal transfinite induction through L(A)

Internally in Q, prove that every member of L_alpha(A) is the value of one of these finite terms.

At alpha=0, use the preceding analysis of TC({A}).

At a successor, a set z in Def(L_alpha(A)) has the form F^A_{alpha,e}(pvec) for an internally finite tuple pvec of members of L_alpha(A). By the inductive hypothesis each parameter has a finite term. Finite choice selects terms for this finite tuple. Attach those terms below a new node labeled (alpha,e). Internally, a finite union of finite trees is finite, so this is a term for z.

At a limit, each element belongs to an earlier stage and already has a term.

This is internal transfinite induction for a first-order predicate with the fixed parameters A,C,R. It applies to all the model's ordinals, without performing external induction along an ill-founded order.

### 3.4 Why the term code and generic indices are old

The representation so far was obtained in Q. We must show that its nongeneric data belong to W.

In Q, replace each generic leaf by the unique index (x,i) naming its value r_{x,i}. The copying enumeration of the generics is available in the full extension, and their pairwise distinctness makes these indices unique. Retain the generic values themselves as a separate parameter tuple.

The remaining data are an internally finite tree, natural-number codes, members of the fixed old set C, generic indices in the old set I times kappa, and internally finitely many ordinal labels alpha. The ordinal labels have a bound beta in Q. Forcing preserves ordinals, so beta is an old ordinal.

Flatten the finite tree and its labels to an internally finite sequence over a ground set built from

\[
C\cup\beta\cup(I\times\kappa)\cup\omega
\]

and finitely many tags. Its length is some n in omega^W. The preservation claim from Section 2 says that this sequence is old. Consequently its parsed term code t and its generic-index tuple b both belong to W.

This proves (3). The stronger preservation fact used here follows from the already specified forcing; it is not a new assumption. QED for the finite-evaluation claim.

## 4. Forcing symmetries and fixed parameters

Fix Z and choose t,b as in (3). Let

\[
B=\operatorname{ran}(b)\subseteq I\times\kappa,
\qquad
C_B=\{x\in I:(\exists i<\kappa)\ (x,i)\in B\}.
\]

Both sets are finite in W. Let g in G^W fix C_B pointwise. For a family of permutations sigma_x of kappa, define

\[
h(x,i,\xi)=(gx,\sigma_x(i),\xi).
\tag{5}
\]

This induces an automorphism of P by transporting conditions. Its canonical-name action satisfies

\[
h\dot r_{x,i}=\dot r_{gx,\sigma_x(i)},
\qquad
h\dot A_x=\dot A_{gx}.
\tag{6}
\]

Because g preserves the graph and coloring, the canonical name of the complete copied graph code A is fixed. Every ground check name is fixed by every forcing automorphism. If h fixes B pointwise, it also fixes the canonical name of the entire generic parameter tuple in (3). Thus all parameters of the same standard evaluator are fixed.

These are automorphisms of forcing conditions and names. The proof does not identify them with automorphisms of the membership structure Q at one fixed generic filter.

## 5. Choose one condition and make its image compatible

By (2), Y is old. By the ordinary truth lemma applied to a fixed standard formula, choose p in K forcing:

> The evaluator in (3) has a unique value z, and for every xbar in check(X_u^0), hat(xbar) belongs to z exactly when xbar belongs to check(Y).

The canonical name of the copying map is included in this assertion. We do not select an arbitrary name for z and assume it is fixed. We use uniqueness of the evaluator's value.

Define the set of coordinate pairs occurring in p by

\[
J_p=\{(x,i):\exists\xi\ (x,i,\xi)\in\operatorname{dom}(p)\}.
\]

Internally |J_p|<kappa. Write

\[
S_x=\{i:(x,i)\in J_p\},\qquad
B_x=\{i:(x,i)\in B\}.
\]

For each x choose a set T_x of size |S_x minus B_x|, disjoint from

\[
S_x\cup S_{gx}\cup B_x.
\]

Such sets exist since the forbidden set has size below kappa. Choose a bijection from S_x minus B_x to T_x, and let sigma_x exchange corresponding elements and fix everything else. The whole family can be chosen in W, where Choice is already assumed. If B_x is nonempty then gx=x; moreover a vertex outside C_B cannot be mapped into C_B. Thus h fixes B pointwise and

\[
h[J_p\setminus B]\cap J_p=\varnothing.
\tag{7}
\]

Any overlap of the domains of p and h(p) therefore lies over a pair in B. That pair and the bit position xi are fixed, so the two conditions have identical values on their overlap. Hence

\[
q=p\cup h(p)
\tag{8}
\]

is a condition extending both. Its domain still has cardinality below kappa.

## 6. Compare the two forced pullbacks

Use the forcing symmetry lemma, which preserves forcing assertions after acting simultaneously on a condition and all names.

Since the parameters of Eval are fixed, h(p) forces that the same evaluator has a unique value z and

\[
\widehat{g\bar x}\in z
\quad\Longleftrightarrow\quad
\bar x\in\check Y
\qquad(\bar x\in\check X_u^0).
\tag{9}
\]

The group element g preserves X_u^0. On the other hand, p forces

\[
\widehat{g\bar x}\in z
\quad\Longleftrightarrow\quad
g\bar x\in\check Y.
\tag{10}
\]

Below the common condition q, the two occurrences of z are equal by uniqueness of the evaluator's value. Therefore q forces

\[
\bar x\in\check Y\quad\Longleftrightarrow\quad
g\bar x\in\check Y
\]

for all xbar in check(X_u^0), equivalently

\[
q\Vdash\check Y=\check{g[Y]}.
\]

Forcing cannot change equality between ground sets. Consequently

\[
g[Y]=Y.
\]

The element g was arbitrary among the ground members of G fixing C_B. Enumerate C_B by a finite tuple c in W. Together with Y in W, this gives

\[
\boxed{
Y\in W\quad\text{and}\quad
\forall g\in G^W\,
\bigl(g\restriction\operatorname{ran}(c)=\mathrm{id}
\ \Longrightarrow\ g[Y]=Y\bigr).
}
\]

This is Lemma 2. QED.

## 7. Nonstandard-model and assumption audit for this lemma

| Point | How it is handled |
|---|---|
| Ground model | The same W satisfying ZFC as in the manuscript. |
| Forcing | The same P; regularity, closure, and short-sequence preservation are proved in W. |
| Definition induction | One first-order induction in Q with fixed set parameters A,C,R. |
| Formula codes | Passed as data to one standard formula for satisfaction of a set structure. |
| Evaluation | One standard formula with internal finite recursion proving functionality. |
| Term data | Old by preservation of sequences of length below kappa from any ground set. |
| Support | Finite in W, as stipulated in the manuscript. |
| Automorphisms | Ground members of G^W, with fiber permutations selected in W. |
| Truth lemma | Used only for fixed standard formulas. |
| Invariant output | Established by unique evaluation; no unsupported invariant-name choice. |
| Target Choice | No assumption of Choice in N=L(A). |

The proof establishes internal finite support. If an externally finite support or invariance under all external graph automorphisms were requested, that would be a different, stronger statement. Those strengthened statements are neither used nor established here.

The proof of this lemma uses the copied graph and the action preserving it. It does not require the later power-set cardinal equality, so the support argument is not circular.

## 8. References and formal verification boundary

The argument above gives the missing details directly, with the finite-tree route already sketched in the manuscript. The forcing symmetry principle and the related symmetric-copy construction are standard background; useful primary sources are:

1. Asaf Karagila, *Fodor's lemma can fail everywhere*, Section 2, Lemma 2.1 (forcing symmetry) and Theorem 2.2 (symmetric extensions). https://arxiv.org/pdf/1610.03985
2. Asaf Karagila, *Forcing & Symmetric Extensions*, Section 12.3, Theorem 12.13 (basic transfer theorem). https://karagila.org/files/Forcing-2023.pdf
3. Alexander C. Block and Benedikt Löwe, *Modal Logics and Multiverses*, Section 5.1, pp. 7–8 (name quotients over non-well-founded models), and Section 7.4, p. 15, footnote 17 (arbitrary countable models for symmetric extensions). https://www.math.uni-hamburg.de/en/personen/loewe/Publ/block.loewe.kokyuroku.pdf
4. Supplied manuscript *A Power-Set Shift on Scott Cardinals*, p. 2 (model convention), pp. 3–4 (Lemma 2).

This resolves the previously identified mathematical support-generation obligation for Lemma 2. It is not a certification of the remaining lemmas or of the final Boffa/consistency theorem. Full Lean formalization, kernel checking, the five independent locks, and the seven full-project audits remain separate verification tasks. No file in this note postulates the lemma as a Lean axiom or reports an unexecuted checker as passing.
