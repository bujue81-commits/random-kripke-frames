# Finite counterframes for the almost sure logic

**Research note for independent review.** The unrestricted finite model property (FMP) remains undecided here. We reduce the two languages to the same question, prove the finite witness statement for two fragments, and give a separate [hand argument for an oscillating formula](MARKED_KERNEL_IMAGES.md). The Lean verification covers the reductions and both fragments.

## Question and distinction

Every ordered pair of $G_n$, including each loop, is present independently with probability $1/2$. Validity of a formula quantifies over **all** valuations and points. Let $A$ denote the formulas for which $\Pr(G_n\models a)\to1$, with the language understood. The FMP asks whether every $a\notin A$ fails in some finite frame validating **all** of $A$. This strengthens the Kripke completeness question in [Goranko (2020), pp. 265–266](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=17), which also permits infinite witnesses.

The earlier [characteristic-basis result](CHARACTERISTIC_GAP_REVIEW.md) concerned a proper sublogic with the same finite validating frames. Its separating formula belongs to $A$, so it cannot witness failure of the FMP for $A$.

## 1. A common criterion

For a nonempty finite target $S$, let $p_n(S)$ be the probability of a surjective bounded morphism from $G_n$ to $S$. The image of the successor set of each point must equal the entire successor set of its image. We will use the condition $\limsup_n p_n(S)>0$.

**Theorem.** The following are equivalent.

1. The basic almost sure logic has the FMP.
2. The almost sure logic with the universal box has the FMP.
3. For every formula $a$ of the universal language outside $A$, some fixed finite $S$ with $\limsup_n p_n(S)>0$ refutes $a$.
4. For each such $a$ there is a bound $d$ such that the probability of **some** image of size at most $d$ refuting $a$ does not tend to zero.

**Proof.** In the universal language, $S$ validates $A$ iff $\limsup_n p_n(S)>0$. This is [Goranko, Proposition 4.2(ii)](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=15) in probability notation. Validity passes to images. Conversely, if $p_n(S)\to0$, the characteristic formula excluding $S$ belongs to $A$ and fails on $S$. Thus 2 and 3 agree. There are only finitely many labelled relations of size at most $d$, so 3 and 4 agree by the finite union bound. A witness with positive limsup works for basic formulas too.

To prove 1 implies 3, translate every universal box to a double local box. On frames where every pair is joined by an exactly two-step walk the translation is truth preserving. Such frames occur with probability tending to one. A basic counterframe validating all of $A$ might have several components. For $Q=\Box\Box p$ it validates

$$
 (Q\to(p\land\Box Q))\land(\neg Q\to\Box\neg Q).
$$

This holds since the displayed formula is almost surely valid. With $T(x)=R^2[x]$, arbitrary valuations give $x\in T(x)$ and $T(x)=T(y)$ on each edge $xRy$. Thus the set $T(x)$ at the failure point is successor-closed and two-step universal. Basic truth restricts to this component and valuations there extend to the parent frame. It therefore validates every translated member of $A$, and the original universal formula still fails on it. This proves 3.

**Negative criterion.** Failure of the FMP is equivalent to one fixed formula whose failure probability does not tend to zero, while for every fixed $d$ the probability that *all* images of size at most $d$ validate it tends to one. There is no claim that the two probabilities have limits in general. See [AlmostSureFMP](../RandomKripke/AlmostSureFMP.lean), in particular `almost_sure_fmp_iff` and `fmp_failure_iff`.

### A criterion using only valuations on the sample

The following two reformulations are unconditional Lean results. For a valuation $V$ put
$$
 c_0(x)=\{p:x\in V(p)\},\qquad
 c_{j+1}(x)=\big(c_j(x),\{c_j(y):xRy\}\big).
$$
Each round refines the previous partition. Write $w_j$ for its number of classes. The successor component is a **set**. Edge counts are irrelevant to bounded morphisms.

**Exact order.** Fix a formula $a$ and an integer $m\ge 0$. Some positive image of order at most $m$ refutes $a$ if and only if the following event has positive upper limiting probability. On the sample there exist a valuation $V$ and a point $x$ with $x\not\models_V a$ and $w_m\le m$. See [Refinement](../RandomKripke/Refinement.lean), especially `refined_failure_iff` and `bounded_refutation_iff`.

Indeed a bounded morphism preserves all colours when the valuation is pulled back. Conversely start with the failure point at round zero. If $j+1$ representatives distinct at round $j$ fail to cover round $j+1$, append a point of a missing colour. The list remains distinct at the new round. Reaching round $m$ this way would contradict $w_m\le m$. At the first successful cover every point agrees with its representative both at round $j$ and at round $j+1$. Points in each class therefore have exactly the same successor classes. The projection is a surjective bounded morphism, and the entire valuation descends to the quotient. On the empty sample neither kind of failure occurs. The last step is the finite union over all target relations up to order $m$ from Section 1. The valuation, failure point and projection can all vary with the sample.

**Stopping time.** Say that round $d$ is stable when $c_d(x)=c_d(y)$ implies $c_{d+1}(x)=c_{d+1}(y)$ for all $x,y$. No later round splits a class. Require all letters absent from $a$ to be false everywhere. By [Stabilization](../RandomKripke/Stabilization.lean), `fmp_stabilization_iff`, the FMP in either language is equivalent to the following assertion for every formula $a$ outside the almost sure logic in the universal language.

> There is a fixed $d$ for which the event that **some** refuting valuation on the sample is stable at round $d$ has positive upper limiting probability.

If $r$ counts atom occurrences in $a$, put $B_0=2^r$ and $B_{j+1}=B_j2^{B_j}$. Listing an initial word and then pairs of a colour and a set of colours bounds $w_d$ by $B_d$. A stable witness gives the exact-order condition at $m=B_d$. Conversely a positive image of order $m$ supplies pullback valuations stable by round $m$ after setting unused letters false on the image. The restriction on unused letters matters for the uniform bound on the initial partition.

Thus a counterexample to FMP would require one formula with persistent failures for which, for every fixed $d$, with probability tending to one **all** refuting valuations on its alphabet still split at round $d$. The high probability assertion is vacuous on samples validating the formula. No conditional limit given failure is assumed. For explicit graphs illustrating two and three rounds see [Minimum orders](RESERVE_MINIMA.md).

### The size of the diamond truth sets

The [logarithmic operand theorem](LOG_OPERANDS.md) gives a sufficient condition for bounded stabilization and an exact zero-one law for the size-restricted failure event. For a fixed list of $d$ diamond operands take the union of those truth sets of size at most $(2d+1)\log_2 n-2\log_2\log_2 n+O_d(1)$, with the precise cutoffs in the theorem. If the formula has no finite positive counterimage, then with high probability every refutation has union size greater than $\lfloor\log_2 n\rfloor-2\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor-6-3d$. A formula with recurrent failures valid on every frame of Section 2 can attain the leading coefficient one and still have a five-point counterimage. See [LogTransfer](../RandomKripke/LogTransfer.lean), `fmp_iff_log_mass`, and [LogSharp](../RandomKripke/LogSharp.lean).

The [sparse omission theorem](SHADOW_FRAMES.md) supplies a different family of finite images with probability tending to one. An eight-point quotient realizes a three-letter rule that has no realization on any frame of Section 2. Almost all samples have a realization, and every realization there exceeds the logarithmic lower threshold with high probability.

For three-letter local rules the [uniform exclusion test](RULE_EXCLUSION.md) also gives a necessary condition for recurrent failure of an exclusion formula. Combined with the [overlap theorem](CROSS_PAIRS.md), it rules out 183 specified rules and all their subrules on a common high-probability event. The test can preserve a valuation while removing impossible rows, both on typical samples and on every positive image.

## 2. A finite frame that occurs with probability tending to one

Start with any relation $S$ on $m$ old points. Preserve all its edges. Add a point for each pair $(I,O)$ of subsets of the old points, with incoming neighbours $I$ and outgoing neighbours $O$ among the old points. Put every directed edge, loops included, among the new points. Denote the result by $H(S)$, of order $m+4^m$.

**Lemma.** For each fixed $S$, $p_n(H(S))\to1$. Consequently $H(S)$ validates the entire almost sure logic.

For a list of $j$ distinct vertices, prescribe all $2j$ directions to a fresh vertex and its loop bit. The probability that no outside vertex works is $(1-2^{-(2j+1)})^{n-j}$. A union bound over at most $n^j 2^{2j+1}$ requests for each $j\le m+1$ gives simultaneous success with probability tending to one. Embed $S$ by adding one point at a time. Map each other vertex to its pair of incidence sets. Every pair occurs. An outside vertex hits every pair by including itself as the extra parameter in the request. For a vertex of the embedded $S$ the first bit vector decides whether it reaches a given pair. These observations prove equality of successor images.

The integer counting argument in [SignedExtensions](../RandomKripke/SignedExtensions.lean) includes the random loop and allows both directions to be prescribed separately. [ProfileFrame](../RandomKripke/ProfileFrame.lean) proves the image statement and gives a finite indexing.

## 3. Basic modal depth at most two

**Theorem.** Let $a$ be basic of modal depth at most two, with $s$ nodes in the primitive syntax tree. Then its almost sure validity agrees with validity on the countable random frame. If it fails there, there is a fixed counterframe of size at most $2^s+4^{2^s}$ whose image probability tends to one. In particular the validity probability tends to zero in that case.

**Proof.** A failure on the countable random frame can be retained after making one vertex a two-way centre. For each local diamond, mark one witness to the operand if possible and one point failing the diamond if possible. A common two-way neighbour of the finitely many marks exists by the extension property. Adding all edges to and from that neighbour preserves subformula truth, by induction. Filter by subformula truth values, with an edge between two classes whenever some representatives are related. This retains a centre $c$ and a failure on a frame $S$ with at most $2^s$ points.

Keep the valuation on the old part of $H(S)$. At each new point $(\varnothing,\{i\})$ copy the valuation at $i$. At every other new point copy the valuation at $c$. No old point sees the special copies. The remaining new successors of an old point have the atomic values of a successor it already had, namely $c$. Every new point sees a copy of every old atomic valuation. Thus new successors of old points agree with $c$ through depth one. Truth through depth two is preserved at each old point. The lemma gives the required counterframe. The converse uses the [transfer of base validities](../RandomKripke/CentreTransfer.lean) to $A$.

This argument also permits global tests with no local diamonds inside their scope. It places no bound on the number of letters. The displayed size bound is coarse. See [CentredFiltration](../RandomKripke/CentredFiltration.lean) and [DepthTwo](../RandomKripke/DepthTwo.lean).

## 4. A single distinct local diamond operand

**Theorem.** Allow arbitrary Boolean operations and universal boxes. Suppose every local diamond has the same operand $b$ after expanding local boxes by duality. Such a formula belongs to $A$ iff it is valid on every finite two-step universal frame without a kernel. Every failure outside $A$ has a fixed finite counterframe validating all of $A$ with image probability tending to one. The witness also works for the double-box translation. The validity probabilities of the original formulas obey a zero-one law.

A kernel here is a nonempty set $P$ such that $P(i)$ iff $i$ has no successor in $P$. Almost sure absence of a kernel is the length-one case of [fair_missed_cycle](../RandomKripke/MissedCycleLimit.lean), the classical kernel result discussed by [Goranko, p. 262](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=14).

**Proof.** Fix a countervaluation on a finite two-step universal kernel-free frame $S$. Let $P$ be the truth set of $b$, and $D$ the set of vertices hitting $P$. Assign each new point of $H(S)$ an old point whose entire valuation it copies. We ensure that hitting the lifted $P$ agrees with membership of the assigned point in $D$.

* If $r\in P\cap D$, copy $r$ at $(\varnothing,\{r\})$. Every new point now hits the lifted set. If $D$ is the whole frame, copy $r$ everywhere else. Otherwise take a two-step walk from a point outside $D$ to $r$. Its middle point is in $D\setminus P$. Copy it everywhere else. Every old point keeps its previous hit status.
* If $P\cap D$ is empty, some $c$ lies outside $P\cup D$, since otherwise $P$ would be a kernel. Copy $c$ wherever $O$ misses $P$. For $O$ hitting $P$, choose a predecessor of one such member of $P$ by two-step universality. That predecessor belongs to $D\setminus P$. No new point then belongs to the lifted set.

The assignment fixes old points, so it is onto. Induction preserves all subformulas, using surjectivity for the universal box. Conversely a kernel cannot be lifted by any assignment preserving its hit test. No new point can belong to a kernel since it has a loop, yet a new point with empty outgoing mask sees only new points. This proves the precise obstruction for this construction. Since the two frame conditions hold almost surely, the equivalence and zero-one law follow. See [OneTestFMP](../RandomKripke/OneTestFMP.lean).

## 5. What remains

These fragments yield witnesses of probability tending to one. Such witnesses cannot suffice for all formulas, since an oscillating failure probability can have liminf zero. The [two-target calculation](MARKED_KERNEL_IMAGES.md) treats a specific obstruction of that kind. A natural next question is whether every formula with two distinct local diamond operands has a counterframe with positive image limsup whenever it lies outside $A$. In this fragment the finite assignments must preserve **both** hit patterns at each point. The one-test construction gives no such simultaneous guarantee.

The [follow-up on independent unions](INDEPENDENT_TESTS.md) gives an exact criterion for simultaneous assignments and a decision procedure under an independence guard, including oscillating cases. A [separate reduction](TWO_TEST_TABLES.md) isolates 29 support tables for the one-letter, two-test question without this guard. The [completion draft](TWO_TEST_COMPLETION.md) treats them and gives a 748-point bound. The follow-up uses hand proofs for probability estimates.

## Reproduction

Run `python experiments/verify_as_fmp.py --replay` with Python 3.11+ and the pinned Lean toolchain. The [runner](../experiments/verify_as_fmp.py) rebuilds 35 local modules, checks 11 public statements and the dependencies of 418 theorem declarations, replays the kernel, then runs [finite audits](../experiments/as_fmp_audit.py). The proofs concerning the signed extensions, the FMP reduction and the two fragments use the independent fair-edge model. The marked-target probability estimates remain hand arguments.
