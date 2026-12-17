# Relative non-finite axiomatizability of almost sure frame validity

For the one-variable strengthening and simultaneous sharp bounds see the [standalone paper](../output/pdf/MISSING_EDGES.pdf) and [review instructions](MISSING_EDGES_REVIEW.md). This earlier argument uses the full characteristic diagram. The separate [Lean construction](../RandomKripke/CycleSeparator.lean) instead uses disjoint peripheral sets and dispenses with the hypothesis that a separating formula exists.

Research draft for independent review. The main argument is self-contained apart from the standard description of the countable random frame. It proposes a proof of [Goranko, AiML 2020, Conjecture 4.8, p. 265](https://www.aiml.net/volumes/volume13/Goranko.pdf). It requires neither Conjecture 4.5 nor a classification of finite targets. Section 5 gives a separate quantitative refinement.

## 1. Statement

Write \(G(n,p)\) for the frame on \([n]\) in which all ordered pairs, including loops, are present independently with fixed probability \(0<p<1\). Write \(A_p\) for the formulas whose **frame validity** has probability tending to one, and \(R\) for the logic of the countable random frame. Use either the basic modal language or its extension with the universal box \([U]\), interpreted over all points. Use the same language for both logics. At \(p=1/2\) these pairs are Goranko's \(ML^{as},ML^r\) and \(ML_U^{as},ML_U^r\).

**Theorem.** For every finite \(\Gamma\subseteq A_p\) there is a finite frame validating \(R\cup\Gamma\) and refuting a formula of \(A_p\). Thus no finite list of additional modal axioms axiomatizes \(A_p\) over \(R\), even allowing uniform substitution, modus ponens and necessitation. The separation already holds for semantic consequence over finite frames.

Let \(D_m\), \(m\ge2\), have a centre \(c\) and peripheral points \(0,\ldots,m-1\). All edges are present except \(i\to i+1\) modulo \(m\). **Any** \(m\ge2\) exceeding the maximum number of modal operator occurrences in a member of \(\Gamma\) works. In particular a formula in \(A_p\) falsifiable on \(D_m\) needs at least \(m\) local modal operators. The sharper count uses distinct local modal subformulas, ignoring universal operators.

Here is the mechanism. Each missing edge is the only edge absent in its row. A particular diamond test can detect the restoration of at most one such edge. Restoring any one turns a target of vanishing probability into a target of probability tending to one.

## 2. Two image estimates

A surjective bounded morphism \(f:G\to F\) is a surjection satisfying \(f[R_G(x)]=R_F(f(x))\) at every point. Equivalently, all fibres are nonempty and each row hits precisely the prescribed fibres. Denote existence by \(G\twoheadrightarrow F\). Set \(\rho=1-p,\ B=1/\rho,\ L=\log_B n\). All asymptotics fix \(p,m\).

### 2.1. The cycle has vanishing probability

We prove \(\Pr(G(n,p)\twoheadrightarrow D_m)=O(L^{-m/2})\). In any successful partition with peripheral fibres \(A_i\), one has the exact identity
\[
 A_{i-1}=N(A_i),\qquad N(S)=\{x:R_G(x)\cap S=\varnothing\}.
\]
Indeed only the predecessor misses that column. This also forces \(N(A_{i-1})\ne\varnothing\).

Put \(b=\lfloor L-3\log_B L\rfloor\). For any fixed nonempty \(S\) of size below \(b\), expose just the columns in \(S\). The binomial variable \(|N(S)\setminus S|\) has mean at least \((1-o(1))L^3\). The probability it is below \(L^3/2\) is \(e^{-\Omega(L^3)}\). Otherwise a row missing all of \(N(S)\) must miss those at least \(L^3/2\) points outside \(S\), in fresh columns. The conditional probability that any such row exists is at most \(n\rho^{L^3/2}\). A union bound over \(e^{O(L^2)}\) sets rules out every small fibre except with probability \(e^{-\Omega(L^3)}\).

If a fibre has at least \(h=\lceil8L\rceil\) points, choose \(h\) of them and \(b\) points from each adjacent fibre. For \(m=2\) use the same adjacent set twice. There are \(2hb\) distinct forced zero bits, even in that case. The union bound \(n^{h+2b}\rho^{2hb}=e^{-\Omega(L^2)}\) suffices.

For remaining sizes \(b\le a_i=|A_i|\le h\), put \(q_i=\rho^{a_i}\). Count disjoint peripheral fibres and leave the rest for the centre. For each column block \(i\), precisely the rows in \(A_{i-1}\) must miss it. Ignoring hits on the centre gives an expected count at most
\[
 \frac{n^{\sum a_i}}{\prod_i a_i!}
 \prod_i q_i^{a_{i-1}}(1-q_i)^{n-a_{i-1}}
 \le (1+o(1))\prod_i\frac{e^{-nq_i}(nq_i)^{a_{i-1}}}{a_{i-1}!}.
\]
The error is uniform since \(q_i\le BL^3/n\). If some \(nq_i\) lies outside \([L/4,20L]\), its Poisson mass is \(e^{-\Omega(L)}\) by Stirling's bound, uniformly for \(0.9L\le a_{i-1}\le9L\). This absorbs \(O(L^m)\) profiles. Otherwise there are only \(O(1)\) possible integers per coordinate, and each mass is \(O(L^{-1/2})\). Summation proves the claim.

### 2.2. Restoring any one missing edge gives probability tending to one

Write \(P\) for that frame. The missing arrows on the periphery now form a path. Divide \([n]\) into \(m\) deterministic pools of nearly equal sizes, one per peripheral label. Select \(a=\lceil(1+1/(2m))L\rceil\) points in each. Count by \(X\) the selections whose prescribed missing rectangles are empty. For two independent uniform selections let \(k_i\) be their overlap in pool \(i\). Independence of edge bits gives
\[
 \frac{\mathbb E X^2}{(\mathbb E X)^2}
   =\mathbb E_{\rm sel} B^{\sum_{ij\in E} k_i k_j},
\]
where \(E\) contains the missing path edges once each. For \(0\le x_i\le1\),
\(\sum_E x_i x_j\le(1-1/m)\sum_i x_i\). The difference is affine separately in each coordinate, so it suffices to test vertex subsets, where \(s>0\) vertices span at most \(s-1\) edges. Taking \(x_i=k_i/a\) bounds the exponent by \((1-1/m)a\sum_i k_i\).

Given the first selection, the second contains any specified \(k\) of its points with probability at most \((2ma/n)^k\), by sampling without replacement. Summing over possible intersections bounds the ratio by
\[
 (1+2ma B^{(1-1/m)a}/n)^{ma}=1+o(1).
\]
Thus \(X\ge\mathbb E X/2\) with high probability. For each fixed selection put all remaining points in the centre. Conditional on the empty rectangles, all required hits use fresh coordinates. Their failure probability is at most \(mn\rho^a+n\rho^{n-ma}=o(1)\). The expected number of incomplete selections counted by \(X\) is \(o(\mathbb E X)\). Markov's inequality finishes the proof. No independence is assumed after choosing a successful selection adaptively.

## 3. An invisible edge

If a finite target refutes a formula, every frame mapping onto it refutes that formula. Pull the countervaluation back along the map and induct on formulas, using successor-image equality for the local box and surjectivity for the universal box. Consequently every target of Section 2.2 validates every member of \(A_p\).

Fix a valuation on \(D_m\) and a formula \(\varphi\). For each distinct subformula \(\Diamond\psi\) mark \(i\) if the truth set of \(\psi\) is exactly the singleton \(\{i\}\). For \(\Box\psi\) use its falsity set instead. Only peripheral singletons count. Each local modal subformula marks at most one point.

If a peripheral \(i\) remains unmarked, restore the edge \(i-1\to i\), retaining the valuation. All subformulas have unchanged truth sets. In the structural induction the Boolean and universal steps are immediate. In the local step only the row \(i-1\) changed, and it already saw every point other than \(i\). A change would require precisely the singleton test excluded by the marking rule.

Thus if \(\varphi\) has fewer than \(m\) distinct local modal subformulas and fails on \(D_m\), it fails on a frame from Section 2.2. In fact its probability of validity tends to zero. The restored edge may depend on the countervaluation. One fixed countervaluation suffices to disprove membership in \(A_p\).

## 4. Separating the logics

The centre of \(D_m\) sees and is seen by every point including itself. By [Goranko, Proposition 3.5](https://www.aiml.net/volumes/volume13/Goranko.pdf), \(D_m\) is a surjective bounded-morphic image of the countable random frame. Thus it validates the whole base logic in either language.

For clarity define the diagram \(\Delta_F\) of a nonempty finite frame \(F\) with one propositional letter \(p_a\) per point. Conjoin the following requirements.

* Everywhere exactly one letter holds.
* Each letter holds somewhere.
* Everywhere \(p_a\) implies \(\Diamond p_b\) for every edge \(a\to b\), and implies \(\neg\Diamond p_b\) for every nonedge.

Use the universal box for “everywhere” and its dual for “somewhere”. An assignment satisfying the diagram is exactly a surjective bounded morphism onto \(F\), via the unique true label. Hence \(\chi_F=\neg\Delta_F\) fails as a frame validity exactly on frames mapping onto \(F\) (compare [Goranko, Lemma 2.3](https://www.aiml.net/volumes/volume13/Goranko.pdf)). In the basic language replace \([U]\) by \(\Box\Box\) and its dual accordingly. This translation works on frames with universal two-step relation. They include \(D_m\) and, with probability at least \(1-n^2(1-p^2)^{n-2}\), the random frame, by testing intermediate vertices distinct from the endpoints.

By Section 2.1 the appropriate version of \(\chi_{D_m}\) belongs to \(A_p\). It fails on \(D_m\) by the identity map. Given any finite \(\Gamma\subseteq A_p\), take \(m\) larger than the indicated syntax bound. Section 3 gives \(D_m\models\Gamma\). Frame validity is closed under the normal rules including arbitrary uniform substitution, even if substituted formulas are much larger than the original axioms. Thus the entire extension still holds on \(D_m\), whereas \(\chi_{D_m}\) does not. This proves the theorem.

The argument rules out arbitrary finite lists of additional formulas, going beyond independence of a family of characteristic formulas. It makes no assertion about a recursive infinite basis, completeness of the characteristic axioms, or calculi with extra inference rules that need not preserve validity on each frame.

## 5. Exact variable and depth bounds

Here modal depth counts each local or universal operator once. The refinement uses two separate probability lemmas. Sections 1–4 do not depend on them.

**Proposition.** For \(v\ge1\), \(d\ge1\), some formula of \(A_p\) with at most \(v\) variables and depth at most \(d\) in the universal language fails on \(D_m\) if and only if
\[
                    m\le(d-1)(2^v-1).
\]
In the basic language the necessary and sufficient condition is
\[
                    m\le(d-2)(2^v-1).
\]
In particular the minimum depth for one variable is \(m+1\) with the universal modality and \(m+2\) without it.

**Lower bound.** At depth 0 the type of a point is its valuation on the \(v\) variables. Recursively record the previous type, the set of previous types reached, and the global set of previous types. Equality of types implies agreement on all formulas of the corresponding depth. Put \(q=2^v\) and let \(s_h\) count peripheral points whose depth-\(h\) type is a singleton in the **whole** frame. Then
\[
                       s_h\le(h+1)(q-1).
\]
At depth 0 the centre uses one colour. At the next step set aside the predecessors of the \(s_h\) singleton peripheral types. Every remaining point sees the full set of depth-\(h\) types, since it misses at most one point and its type is repeated if missed. It also sees the full sets at earlier depths. Its new type among these remaining points depends only on its colour. The centre is among them, so at most \(q-1\) further peripheral points can be singletons. This proves the recurrence.

Depth one cannot distinguish the cycle at a counterexample point from a path obtained by restoring an edge in a different row. For \(d\ge2\) and \(m>(d-1)(q-1)\), some peripheral \(i\) shares its depth-\((d-2)\) type with another point, possibly the centre. Adjoin a point \(z\) receiving all edges, including its loop, and seeing all points except \(i\). Give it the colour of the centre. This new frame is an almost sure image by the [cycle reserve lemma](CYCLE_RESERVE.md), with no marks, one exceptional column \(i\), one ordinary centre and one extra point \(z\).

Through depth \(d-1\) the old types are unchanged and \(z\) has the type of the centre. Indeed the new point contributes a type already seen everywhere, while omitting \(i\) costs \(z\) no type through the preceding depth \(d-2\). This simultaneous induction includes global type sets. One final step preserves depth \(d\) at all old points, without any need for \(z\) to agree with the centre at depth \(d\). Every countervaluation therefore transfers, proving necessity.

**The extra level in the basic language.** Suppose \(d\ge2\) and \(m>(d-2)(q-1)\). Take a countervaluation at a point \(w\). If \(d\ge3\), choose a peripheral \(i\) whose depth-\((d-3)\) type is repeated. For \(d=2\) choose any peripheral \(i\). Use the [rooted partition lemma](ROOTED_MISSING_CYCLE.md) for \(i,w\). Along its subsequence such partitions exist with probability tending to one. Give ordinary classes the colours of their labels, and exceptional points the colour of the centre.

Using **only local types** (omit the global set in the recursion), all ordinary points agree with their labels and all exceptional points with the centre through depth \(d-2\). This is immediate at depth zero. In each induction step, missing \(i\) loses no type for an exceptional point, and the ordinary centre class already supplies the previous type of any exceptional successor. One more step preserves depth \(d-1\) on ordinary classes. The designated ordinary point \(x\) of label \(w\) sees no exceptional point, so it agrees with \(w\) through depth \(d\). The formula fails with probability tending to one along this subsequence, enough to exclude membership in \(A_p\). An outer universal modality could inspect exceptional points even when \(x\) cannot reach them in one step, which is why this last step uses the basic language.

**Upper bound.** For the universal language partition the cyclic order into at most \(q-1\) consecutive intervals of length at most \(d-1\). Give the last point of each interval its own nonzero colour. Colour all other points, including the centre, zero. A Boolean colour test names each interval endpoint. If \(\theta\) names a single peripheral point, then \(\neg\Diamond\theta\) names its unique missing predecessor. Iterating backwards within each interval names every peripheral point by a formula of depth at most \(d-2\). The complement of their union names the centre.

Substitute these names for the letters in \(\chi_{D_m}\). Uniform substitution preserves membership in \(A_p\), and the specified colouring still refutes the result. Its depth is at most \(d\). For the basic language repeat the construction with interval lengths at most \(d-2\). Names then have depth at most \(d-3\), and translating the diagram adds at most three levels, because the names use only local modalities and the diagram has no nested universal modalities. This proves the asserted bounds.

## 6. Reproducibility and scope

Run `python experiments/missing_cycle_logic.py` from the repository root. The program checks both unrooted type transfers and the explicit naming construction. Run `python experiments/rooted_cycle_audit.py` for local type comparisons with varying visibility of exceptional points and an exhaustive finite first-moment check. Finite checks do not establish either probability estimate or non-finite axiomatizability.

Run `lean RandomKripke/InvisibleEdge.lean` to check the [semantic argument](../RandomKripke/InvisibleEdge.lean) with Lean 4.36 and Std. The formal version counts diamond occurrences with box treated as a derived operator. It proves the transfer under column repair, preservation by surjective bounded morphisms, and soundness of the normal rules. The theorem `not_generated` is conditional on three facts. Each cycle validates the base, each repair validates the target logic, and each cycle refutes some target formula. Their applications here use the hand proofs in Sections 2–4. The asymptotic estimates, diagram construction and Section 5 have no Lean certification. The draft awaits independent review. For background see the [literature notes](../docs/MARKED_CYCLES_REVIEW_ZH.md).
