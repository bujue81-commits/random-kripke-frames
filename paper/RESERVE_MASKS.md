# Arbitrary reserve memberships and exterior hits

**Hand proof for review.** This gives a decision criterion for a restricted family of tables with any fixed number of tests. It extends [the two-colour analysis](RESERVE_SPLIT.md) to arbitrary deletion of exterior rows and permits overlapping reserve memberships. The two probability assertions below are hypotheses of the [Lean transfer](../RandomKripke/ReserveTransfer.lean). The sparse selection bounds, the mark cap and the logical implications have Lean proofs. The unrestricted finite model property remains open.

## 1. The table and the criterion

Each directed edge on $n$ labelled points, including each loop, is sampled independently with probability $1/2$. Write $A$ for the core test, $B$ for the mark test and $J$ for a nonempty finite set of additional test indices. All tests are nonempty. A point has one of the following memberships, with the indicated set of tests hit by its successors.

| Membership | Hits |
|---|---|
| $A$ alone | $J$ |
| $B$ alone | $J$ |
| $M$ for $M\in\mathcal M$ | $J$ |
| none | $A$, mark bit $u$, reserve set $I$ |

Here $\mathcal M$ is any family of nonempty subsets of $J$ covering $J$. Every membership in the family occurs. The mark bit is one exactly when $B$ is hit. Call points with no membership exterior. A row of this last kind is denoted by $(I,u)$. Let $\mathcal H$ consist of unions of subfamilies of $\mathcal M$, including the empty union. Only $I\in\mathcal H$ can occur. For each such $I$ specify exactly which bits occur, by a subset $F_I\subseteq\{0,1\}$. Every retained row has a fixed positive lower demand on its number of distinct points.

Call $M\in\mathcal M$ **safe** if
$$
  F_I=\{0,1\}\quad\text{for every }I\in\mathcal H\text{ with }M\subseteq I.
$$
Let $\mathcal G$ denote the safe memberships. The test can be performed by deleting every membership contained in any union lacking a bit.

**Criterion.** The demands occur on a fixed positive image exactly when all three conditions hold.

1. The demand on $B$ is one.
2. $\mathcal G$ is nonempty.
3. If $F_\varnothing\ne\varnothing$, then $\bigcup\mathcal G=J$.

A positive image is a fixed finite frame such that the probability of a surjective bounded morphism onto it has positive upper limit. On rejection, realization probability tends to zero. On acceptance, the positive image implies positive upper limit for realization by pulling back the tests. The order of the image may depend on the table and demands, but is independent of $n$.

For example take $\mathcal M=\{12,13,1\}$, using concatenation for sets of indices. Retain both bits for $12,13,123$, only bit zero for $1$ and only bit one for the empty union. The safe memberships $12,13$ together cover all indices. The bounded membership $1$ supplies a hit without either of them. If bit zero for $13$ is removed, the safe memberships no longer cover index 3. The empty-union row then prohibits realization in a positive image. Deleting that row as well restores acceptance.

For $d$ disjoint reserve colours, an empty-union hit requires all nonempty patterns to have both bits. Without such a hit one colour must have both bits on **every** superset, and the remaining patterns are arbitrary. The number of accepted masks at unit demand is
$$
 3+\sum_{i=1}^d(-1)^{i+1}\binom di\,4^{2^{d-i}-1}.
$$
The first term counts nonempty choices at the empty union. In the other case, fixing $i$ safe colours leaves free exactly the nonempty subsets avoiding all $i$. This gives 4, 10 and 184 accepted masks for $d=1,2,3$ respectively.

## 2. Uniform necessity

We prove the claim called `reserveNecessity` in Lean, for distinct core and mark indices and at least one reserve index. All statements are uniform over assignments at fixed test count. There are only finitely many membership families.

The [mark cap](../RandomKripke/ReserveSupport.lean) applies because $S=A\cup B$ is independent and every source hitting $B$ hits $A$. With high probability $B=\{x\}$. Then $(S,x)$ is a successful placement as in [Craig Depth](CRAIG_DEPTH.md#a-missing-member-recurs). Let $k=|S|$. The set $E$ of points outside $S$ blank on $S$ is exactly the union of reserve memberships. Write $t=|E|$ and $V=[n]\setminus(S\cup E)$. Thus $V$ is exactly the set of exterior points.

We use the following [localization estimates](RESERVE_ORDER.md#localization-for-the-lower-bound), recalling their derivation to specify what we condition on. Put $\lambda=n2^{-k}$. The expected number of successes at $k$ is
$$
 k\Pr(\operatorname{Bin}(n,2^{-k})=k)
 \le C\sqrt k\exp[-k(\lambda/k-1-\ln(\lambda/k))].
$$
The bound follows from Stirling and $k2^{-k}=O(1)$. Outside any fixed neighbourhood of 1 for $\lambda/k$, it is summable over $k$ and vanishes for each fixed $k$. In a sufficiently small neighbourhood only constantly many sizes remain and $\log_2 n=k+\log_2 k+O(1)$. Given one specified success, $t$ is binomial with parameters $n-k$ and $1/(2^k-1)$. Its variance is comparable to $k$ on the retained sizes. Its largest point mass is $O(k^{-1/2})$ by Stirling at the mode. Thus at each specified $(k,t)$ the expected number of successes is $O(1)$. For any fixed $\epsilon>0$, by first narrowing the neighbourhood and then applying binomial tails we may impose $(1-\epsilon)k\le t\le(1+\epsilon)k$ at an error tending to zero, even after multiplying by the $O(\sqrt k)$ placement mean.

Given a specified success and the identity of $E$, edges into $E$ are fresh. Rows in $V$ have independent fair mark bits and independent uniform nonzero words on $A$. We have not conditioned on a reserve assignment or any exterior pattern.

* If $F_\varnothing\ne\varnothing$, some row in $V$ misses $E$. This has probability at most $n2^{-t}$. Summing over $t>\log_2 n+K$ with the bounded placement mean per size pair costs $O(2^{-K})$. We may use the cutoff on $t$ without conditioning any rows on a miss.
* No set of at most $a=\lfloor(\log_2 k)/2\rfloor$ points in $E$ is hit by every source in $S$, except at probability at most $(a+1)(2k)^a\exp(-k2^{-a})$. This beats every polynomial. Each reserve index therefore has more than $a$ suppliers, since every source in $S$ must hit it.

Let $p=|\mathcal M|$. For a proposed assignment and an attainable $I$, let $H$ consist of all points in $E$ whose masks are contained in $I$, and write $s=|H|$. For any specified bit, an exterior row realizes $(I,u)$ if it has that bit, misses $E\setminus H$ and hits every mask class in $H$. These classes are nonempty and their union of masks is $I$. For this sufficient event a lower bound is
$$
             2^{-1-p} 2^{s-t}.
$$
Only the identities and labels **inside** $H$ need to be specified. For each $s$ there are at most $(2kp)^s$ such choices. The remaining memberships outside $H$ never enter this event.

The largest class has at least $t/p$ points. For every union containing its mask, $s\ge t/p$. Choose $\epsilon<1/(4p)$ above. Then $t-s\le (1-1/(2p))k$, and the expected number among $|V|\sim n$ independent rows is exponentially large in $k$. Absence has probability at most the exponential of the negative mean, beating even the union over all choices and placements. Thus the largest class is safe.

If the empty union occurs, each reserve index belongs to some class of size at least $a/p$. We show all such classes are safe. At the stronger cutoff $t\le\log_2 n+K$, the mean for each required union is at least $c_{K,p}2^s$. For $s\ge a/p$,
$$
 \sum_{s=\lceil a/p\rceil}^{2k} (2kp)^s\exp(-c_{K,p}2^s)
$$
decays faster than any inverse polynomial in $k$, since $2^s/(s\ln(2kp))$ tends uniformly to infinity there. All bounds survive the first-moment sum over placements, sizes and the fixed number of unions and bits. Letting $K$ grow after taking the upper limit proves the coverage assertion. This excludes every rejected support on positive images too, since exact support and lower demands survive pullback.

## 3. Structure of both positive constructions

We prove the target assertion `reserveTargets`. Choose a common integer $b\ge1$ at least the largest non-mark demand. Keep the mark as one point. Select a family of large memberships $\mathcal L\subseteq\mathcal G$ and call the others small. In the sample, $C$ is the union of the large classes in $E$. An **ordinary** exterior pattern is one whose union $I$ contains some member of $\mathcal L$. Both bits are required for every such union. Each remaining retained pattern is **exceptional**. Make an ordered list of at least $b$ copies of each exceptional pattern, containing no others. Denote its length by $r$. We will retain $r$ individual exterior points $W$ with those patterns. Ordinary points are $V\setminus W$.

Both constructions use $n=k2^k$. We split $A$ and $C$ each into $L$ pieces. A piece becomes a vertex and carries its assigned membership. The small memberships will either be split into pieces or kept as individual points. The mark and $W$ remain individual vertices. For ordinary rows a signature records

* the mark bit and all bits into $W$,
* which small pieces or individual small vertices are hit,
* the list of missed pieces among the $2L$ core and large pieces.

Only specified lists of misses are retained. All other signature bits range freely. Create $b$ vertices per retained signature, with empty membership, seeing exactly the recorded destinations among the vertices so far. **Every** vertex sees every signature vertex, loops included. There are no edges beyond the stated ones.

In both constructions a retained signature hits some core and some large piece. Every ordinary union is realized by the following choice. Hit all large and small pieces whose memberships are contained in $I$, miss the others, and hit every core piece. This misses fewer than $L$ core and large pieces together. Taking all contained memberships gives exactly $I$ because it is an attainable union. The two constructions differ in how the exceptional points are found.

## 4. No empty union: choose sparse rows first

Choose one safe $M_0$ and take $\mathcal L=\{M_0\}$. Every exceptional $I$ is nonempty and is a union of small masks. Fix $r$ as above, allowing zero. Write $L=g2^r$, with $g$ a positive integer making $L\ge b$.

**Fixed target.** Split each small membership into $L$ pieces too. Index the pieces of each kind by an $r$-bit word and a copy number in $[g]$. All pieces and the mark see every reserve piece, no core piece and no mark. Each piece sees exactly the members of $W$ in its word. The mark sees every member of $W$. Each exceptional point sees every core piece, all of $W$, the mark according to its bit and exactly the small pieces whose masks are contained in its prescribed union. It sees no large piece. Retain the ordinary signatures missing fewer than $L$ core and large pieces together.

**Scale.** Take $q=2^h$, $k=q^2$, and $j=\lceil4q/h\rceil$ for growing integers $h$. Given a specified successful placement, impose
$$
                k+q\le t\le k+2q.
$$
The conditional probability tends to $\Phi(2)-\Phi(1)>0$ by the binomial central limit theorem. Fix the identity of $E$ in this interval. We have $j=o(q)$, $j/\log k\to\infty$ and $j^2/t\to0$.

**Selection.** If $r>0$, divide $V$ by labels into $r$ nearly equal blocks. In each block select the first row with the prescribed mark bit and exactly $j$ hits on $E$. At this point no small memberships have been assigned. The qualification probability is
$$
      p_j=2^{-t-1}\binom tj,\qquad
      np_j\ge k2^{2q-1}.
$$
Indeed $j\le q$, $jq\le t$ and $\binom tj\ge q^j\ge2^{4q}$. All blocks succeed with probability tending to one. Conditional on the successful indices, the chosen supports are independent uniform $j$-subsets of $E$. The chance of any intersection is at most $\binom r2 j^2/t=o(1)$. [ReserveSparse.lean](../RandomKripke/ReserveSparse.lean) proves the integer lower estimate, the block failure bound and the collision estimate after clearing denominators. In `reserve_sparse_block` one may use a block-size divisor $2r$ for large $k$.

**Assigning small memberships.** Condition on the chosen indices and disjoint supports. For each selected row partition its $j$ hit positions nearly equally among *all* small masks contained in its union. Each resulting portion has size $\Omega(j)$. Also allocate $j$ unused positions to each small mask. Make these choices by label order. This is possible since only $O(j)=o(q)$ positions are used. Give the rest of $E$ membership $M_0$. Thus $|C|=t-O(j)$. With no selected rows just use the additional allocations.

**Splitting by words.** The columns of $W$ are fresh. Require the mark and $W$ to see all of $W$, at constant probability $2^{-r(r+1)}$. Group $A,C$ and each small portion by their outgoing words on $W$, then split each word group evenly up to rounding into $g$ copies. For a small mask, merge corresponding copies from its different portions. Thus every selected row hits all pieces of each prescribed small membership and none of the others, provided every portion supplies every word and copy. This happens with probability tending to one by concentration, with small piece sizes $\Omega(j)$.

With probability bounded below independently of $k$, each core piece differs from $(k-1)/L$ by at most $q/(10L^2)$ and each large piece from $|C|/L$ by at most $q/(10L^2)$. For $r>0$ apply the multinomial central limit theorem to the independent word counts for $A,C$, restricting each normalized vector to a small neighbourhood of zero on its zero-sum hyperplane. The $g$-way rounding costs at most one per piece. For $r=0$ the sizes follow by rounding alone. These estimates are uniform over the selected identities.

**Effect of choosing the first row.** After the conditioning above, the ordinary rows remain independent on the columns used for their signatures. In a block, each row preceding the chosen index has its original law conditioned on *failing* qualification. Each later row has its original law. This follows by factoring the event specifying the first success into separate row tests. Splitting into pieces used only the $A,E$ sources on the columns of $W$. For an ordinary signature event of original probability $z$, a preceding row has probability between
$$
          \max(0,z-p_j)/(1-p_j)\quad\text{and}\quad z/(1-p_j).
$$
Here $p_j\le 2^{-k+o(k)}$ by $\binom tj\le t^j$. We never require independence from a test on that very row.

Let $M$ be the total size of all missed pieces including small ones. Before the preceding-row correction, the signature probability for lists leaving at least one core piece is
$$
     \frac{2^{-1-r-M}}{1-2^{-|A|}}\prod_{G\ \mathrm{hit}}(1-2^{-|G|}).
$$
The product over hit pieces tends to one. With fewer than $L$ missed core and large pieces, $M\le(1-1/L)k+O_L(q)+O(j)$. The original probability dominates $p_j$ by an exponentially growing factor, and the corrected expected count grows faster than any polynomial. A possible list with at least $L$ such misses includes a large piece because every row of $V$ hits $A$. Taking $L$ misses including that piece gives $M\ge k+q/(2L)$ for large $k$ by the size bounds. The corrected total expected count of forbidden signatures tends to zero.

For fixed demands the number of signatures is fixed. The variance of each sum of independent indicators is bounded by its mean even when their probabilities differ. Thus with high conditional probability every allowed signature has at least $bk^3$ points and there are no others. The selected rows see every core piece with high probability since their core words remain uniform nonzero. All $O(k)$ sources in $S\cup E$ see every reserve piece with high probability by a union bound of order $O(k)2^{-\Omega(j)}$. These edges into $E$ have not been tested at those sources.

Split each ordinary class into $b$ parts as evenly as possible. No column of $V\setminus W$ has been inspected. The probability that any source misses a final ordinary part is bounded by $n$ times the fixed number of parts times $2^{-k^3}$. Consequently the map has exactly the prescribed successor images and is onto. For the number $Z$ of completed placements and $Y$ of original successes, $\mathbb E Z\ge c\mathbb E Y$ for some fixed $c>0$ and $Z\le Y$. The [verified second moment](CRAIG_DEPTH.md#a-missing-member-recurs) gives $\Pr(Z>0)\ge c^2/16$ along these sizes. No independence between completions of different placements was used.

## 5. The empty union occurs: keep bounded suppliers

Now $\mathcal L=\mathcal G$ covers $J$. Allocate exactly $b$ individual vertices for each small membership, for a total of $m$ such vertices, called $D$. At least one exceptional pattern occurs, since the empty union contains no large membership. Pad the exceptional list by repeating one of its entries until $L=2^{r+m}\ge b|\mathcal L|$.

**Fixed target.** The $L$ pieces of each of $A,C$ are indexed by words on $W\cup D$. Assign the large pieces cyclically to the large memberships, and distinguish the large piece with word zero. All pieces, the mark and $D$ see every large piece, no core piece and no mark. Each piece sees the individual vertices in its word. The mark and $D$ see all of $W\cup D$. Every exceptional vertex sees all core pieces, all of $W$, the mark according to its bit and exactly those vertices of $D$ whose membership is contained in its prescribed union. It sees no large piece. The large pieces alone supply all reserve indices to the active sources. The small memberships contained in any exceptional union generate that union, since no large membership is contained in it.

Allow ordinary signatures missing fewer than $L$ pieces. At exactly $L$ misses allow also each mixed list (both kinds represented) which leaves the distinguished large piece visible. As in Section 3 the bits on $D,W$ and the mark are arbitrary for each ordinary signature.

**Specified count.** Take $k=2^h$, $n=k2^k$ and require
$$
                     t=k+h+m .
$$
Let $Y_t$ count successful placements with this value of $t$. The [specified-count second moment](RESERVE_SUPPORT.md#a-specified-blank-count) gives
$$
    \mathbb E Y_t\to1/(2\pi),\qquad
    \mathbb E Y_t^2\le\mathbb E Y_t+(\mathbb E Y_t)^2+o(1).
$$
For clarity, the shift by $m$ changes the second binomial mass ratio to $\prod_{i=1}^{h+m} k/(k+i)\to1$. The disjoint-column events still include the blank count, while for intersecting distinct placements the bounds discard both counts. The previous overlap sum is therefore unchanged.

For a specified placement satisfying this count fix the identity of $E$, take its first $m$ points as $D$ and let $C=E\setminus D$. Let $W$ be precisely the rows of $V$ missing $C$. Its size has law $\operatorname{Bin}(n-k-t,1/n)$ since $|C|=k+h$. The probability of exactly $r$ tends to $e^{-1}/r!$. Order $W$ by labels and require their mark bits as specified. They cost $2^{-r}$. Require the prescribed edges from $W,D,x$ to $W\cup D$. These bits are still fresh, at a further fixed cost $2^{-(r+m+1)(r+m)}$. In particular the identity of $W$ depended on columns of $C$, never on columns of $D$.

**Completion.** Split $A,C$ by the words on $W\cup D$. As in [the critical construction](RESERVE_SUPPORT.md#realizing-the-target), impose core sizes within $\sqrt k$ of $(k-1)/L$ and nondistinguished large sizes between $|C|/L-4L\sqrt k$ and $|C|/L-3L\sqrt k$. The centered multinomial vectors scaled by $\sqrt k$ have nondegenerate Gaussian limits on their zero-sum hyperplanes. The two required regions have nonempty relative interiors and the vectors are independent. Thus this costs only a fixed positive factor. The distinguished piece absorbs the remaining deviation.

For $V\setminus W$ the words on $A,C$ are independent uniform nonzero words and all bits on $x,W,D$ are fair. Different rows are independent. Given the partition, the probability of any possible signature is
$$
    \frac{2^{-1-r-m-M}}{(1-2^{-|A|})(1-2^{-|C|})}
    \prod_{G\ \mathrm{hit}} (1-2^{-|G|}),
$$
where $M$ counts the missed points among the $2L$ pieces. A possible list must leave a piece of each kind visible. A mixed list of $L$ misses avoiding the distinguished piece has large-piece deviation at most $-3L\sqrt k$. If it includes that piece the deviation is at least $3L\sqrt k$, by taking the complement in the large pieces. This dominates the core deviations and the $O(\log k)$ shift of the means. For other lengths the main term is the list length times $k/L$. Thus $M\le k-\sqrt k$ on allowed lists and $M\ge k+\sqrt k$ on the other possible lists for sufficiently large $k$.

Every allowed class therefore contains at least $bk^3$ rows and forbidden classes are absent with conditional probability tending to one. The sources of $S\cup E$ see every large piece with high probability by fresh edges into $C$. The exceptional rows see all core pieces with high probability from their nonzero words on $A$. The final split and the fresh ordinary destination columns work as in Section 4. If $Z$ counts completed placements, $Z\le Y_t$ and $\mathbb E Z\ge c\mathbb E Y_t$ for some $c>0$. Cauchy–Schwarz now gives a positive lower limit for $\Pr(Z>0)$ along this sequence.

## 6. Logic, scope and checks

For a list of tests take distinct core and mark indices and at least one other index. The guard requires each test somewhere. It requires core and mark memberships to be exclusive, active points to see exactly the reserve indices, and all remaining points to see the core. It places no further restrictions on exterior hits or on intersections among reserve tests.

Let $f$ use only these tests as local diamond operands, including after expanding local boxes. The tests themselves must satisfy the same closure condition. Universal boxes are allowed. **The hand result is a finite model property for the implication from this guard to $f$.** If it fails to belong to the almost sure logic, it fails on a finite frame validating that entire logic. The guard is essential to this conclusion.

* [ReserveGuard](../RandomKripke/ReserveGuard.lean) proves the semantics and syntax of the guard, the uniqueness of the mark under the established cap, and that actual reserve hits are unions. The Lean test count includes the core and mark.
* [ReserveCriterion](../RandomKripke/ReserveCriterion.lean) proves that the criterion and the guard are preserved by exact row matching, with a pullback theorem for surjective bounded morphisms. The equivalence `reserve_support_iff` assumes both probability inputs.
* [ReserveTransfer](../RandomKripke/ReserveTransfer.lean) proves `reserve_guard_fmp` under those same inputs. Section 2 supplies `reserveNecessity` on paper. Sections 3–5 supply `reserveTargets` on paper. In the latter proposition the label bound can be zero, in which case take $b=1$. The natural-number labels just number distinct copies of a row. Only one mark is needed since the sample has at most one. This also explains why the positive premise is about support and arbitrary non-mark lower demands, even if a finite presentation repeats the mark.
* The hand proof gives a decision procedure in principle. Take $b=2^s$ for the number $s$ of subformula occurrences in the guarded implication. Enumerate the finitely many passing supports and their constructed targets, checking validity under all valuations. A countervaluation on any such target precludes almost sure validity. Conversely, a typical sample countervaluation can be transferred to the corresponding target by matching the auxiliary colour given by the subformula truth vector, as in [ColourCapacity](../RandomKripke/ColourCapacity.lean). This uses no test for positivity of arbitrary finite frames. The targets can be extremely large. The procedure below avoids constructing the large positive images during search.

## 7. Bounded presentations and formula search

[ReserveDecision](../RandomKripke/ReserveDecision.lean) gives a smaller conditional decision theorem, `reserve_failure_iff`. Let $s$ count subformula occurrences in $f$ and in each $\Diamond T_i$, summing over the listed tests. Guarded failure is equivalent, assuming the two probability inputs, to the existence of a presentation of size at most $2^s$ satisfying the guard, the safe-membership criterion, uniqueness of the mark and failure of $f$. The relation in a presentation is prescribed by its rows:
$$
                iRj\quad\Longleftrightarrow\quad M_j\subseteq H_i .
$$

The [filtration](../RandomKripke/ReserveDecision.lean) producing this bounded presentation from an arbitrary passing countervaluation is unconditional. Keep one representative of each truth vector. Each declared hit still has a representative witness, and the edge rule introduces no new test hit. Induction on subformulas transfers even nested tests and universal boxes. For the reverse implication the positive construction supplies distinct copies of each non-mark row. Copy all required valuations onto these points and repeat any one valuation on extra copies of the same row. The unique mark needs just one valuation. The same induction preserves the failure. The bound $2^s$ concerns presentations only. It does not bound the order of a frame validating the entire logic.

The [formula solver](../experiments/reserve_decision.py) takes a list of tests beginning with core and mark, followed by one or more reserve tests, and a consequent. The guard is implicit. Use string atoms and the prefix operators `not`, `and`, `or`, `U`, `dia`. Every diamond operand must be a listed test, also inside tests.

```sh
python experiments/reserve_decision.py --query '{"tests":["A","B","C"],"formula":["U",["or",["not",["dia","B"]],["dia","A"]]]}'
python experiments/reserve_decision.py --query '{"tests":["A","B","C"],"formula":["dia","C"]}'
```

The first query returns guarded validity. The second returns a presentation of failure. Membership and hit integers use bit $i$ for test $i$, starting at zero. Each row includes a string of truth values in the displayed atom order. The failure point uses zero-based indexing.

The solver guesses truth values for universal subformulas, then enumerates locally consistent letter assignments and hit masks using the [shared table solver](../experiments/palette_capacity.py). True universal boxes must hold at every chosen row. Each false one needs a witness to failure of its operand. An additional witness is required for failure of $f$. For each possible family of present reserve memberships, keep every locally possible exterior hit with attainable **nonempty** reserve union. Adding any such rows can only enlarge the safe family. It cannot destroy a witness, since exterior membership is empty and all their local choices respect every true box. When the resulting safe family covers all indices, also keep every locally possible empty-union row. Otherwise discard those rows, since no subset of the nonempty patterns can enable them. Discard the family if it has no safe mask. This yields one maximal feasible table per membership family whenever that family is feasible. Enumerate one choice of assignment at the mark. At other rows arbitrary finite multiplicities are possible, so combine witnesses until all obligations are met.

The program reconstructs the displayed relation above and reevaluates the tests and consequent on each returned presentation. The auxiliary function `expand_witness` can produce the explicit positive target and valuation for small cases. The number of copies of each ordinary signature may be chosen separately from $b$, since the ordinary classes in both constructions grow faster than any fixed polynomial. This saves unnecessary copies when only exceptional rows have higher demands. For the [minimum-order examples](RESERVE_ORDER.md), six and seven presentation points suffice for demands one and two respectively. The audit transfers them to explicit targets of orders 34 and 1027 and verifies both languages.

## 8. Reproduction

Run `python -X utf8 experiments/verify_reserve_masks.py` with Lean 4.36.0. The [table audit](../experiments/reserve_masks.py) uses a compressed description for all accepted cases with one through three disjoint reserves at common non-mark demand one and two. It expands selected small frames, checks overlapping memberships, and counts first-success and collision events on small words. For three reserve indices allowing overlaps, 109 membership families cover all three indices. Counting only attainable unions, the criterion accepts 199,399 of 1,399,696 tables. One count enumerates bit pairs on all nonempty unions and checks the coverage condition for the four empty-union options. The second gives every nonempty union lacking a bit weight three and checks the resulting plans. The three disjoint-colour count is a subcase.

The full driver also runs the earlier two-colour audit and the guarded decision checks, including exhaustive maximal-table pruning checks through two reserve indices. These finite checks do not validate the limiting probabilities.
