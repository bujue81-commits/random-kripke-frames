# Three disjoint tests with incomparable hit sets

**Status.** The mark cap and the two mandatory exterior hit patterns are [proved in Lean](../RandomKripke/ReserveSupport.lean). The positive direction below is a **hand proof** using the verified pair estimates and second moment in [AsymmetricCraig](../RandomKripke/AsymmetricCraig.lean). The [finite audit](../experiments/reserve_support.py) checks the target construction. General three-test transfer and the unrestricted FMP remain open.

## An exact support

Use the fair model on labelled directed frames with loops allowed. For each point record its own set of test memberships and the union of the memberships of its successors. An exact support specifies all rows that occur. Each row must occur at least a prescribed positive, fixed number of times.

Consider disjoint tests $A,B,C$. In this table $0$ means the empty set.

| Membership | Hits |
|---|---|
| $A$ | $C$ |
| $B$ | $C$ |
| $C$ | $C$ |
| $0$ | $A$ |
| $0$ | $AB$ |
| $0$ | $AC$ |
| $0$ | $ABC$ |

There are four membership masks and five hit masks, including the incomparable $A,C$. None of the three tests can simply be deleted while retaining all hit distinctions. The active union has internal edges. The table lies outside the hypotheses of [the independent-set classification](INDEPENDENT_TESTS.md), [the three-membership and simultaneous-hit restrictions](JOINT_HITS.md), and [the three nested hit sets](THREE_LEVELS.md). These checks do not rule out other reductions.

**Claim for all 16 choices of exterior rows.** Keep the first three rows and retain an arbitrary subset of the last four. A fixed positive image realizes the resulting exact support with its demands if and only if the demand on $B$ is one and both $AC$ and $ABC$ are retained. If either condition fails, realization probability tends to zero. Otherwise it has positive upper limit, since pulling a valuation back along a surjective bounded morphism preserves the rows and can only increase their multiplicities.

| Exterior hits retained in addition to $AC,ABC$ | Method | Target order at unit demands |
|---|---|---:|
| Neither | Upper fluctuation | 5 |
| $A$ only | Specified blank count, mark bit 0 | 34 |
| $AB$ only | Specified blank count, mark bit 1 | 34 |
| Both | Lower fluctuation | 7 |

Here positive means that the probability of a surjective bounded morphism onto the target has positive upper limit.

The proof also applies to any fixed $d\ge1$ disjoint reserve colours $C_1,\ldots,C_d$ in place of $C$. Write $\mathcal C$ for their set. Every nonempty membership is a singleton and hits exactly $\mathcal C$. The empty membership has all hit rows $\{A\}\cup I$ and $\{A,B\}\cup I$ for nonempty $I\subseteq\mathcal C$, with the two rows for empty $I$ optional.

## Necessary conditions

The union $A\cup B$ is independent. Every source hitting $B$ also hits $A$. Hence each member of $B$ is missing as a singleton trace on $A\cup B$. With high probability there is at most one such member by [TwoTraceLimit](../RandomKripke/TwoTraceLimit.lean). The resulting bound on $B$ passes to surjective bounded-morphic images by pulling back the two sets. This works for arbitrary additional tests. The formal statements are `fair_mark_capacity` and `positive_mark_capacity`.

Choose $a\in A$, $b\in B$ and $c\in C$. With high probability the signed three-point extension property holds. Since $B=\{b\}$, for either bit there is a source seeing $a,c$ with that bit on $B$. It must have empty membership because no member of the three tests sees $A$. This gives both mandatory rows. The formal statements `fair_mark_coverage` and `positive_mark_coverage` give these witnesses even with the points $a,c$ specified. For the image statement, lift the tests before applying the argument so that the **whole fibre** of the mark is subject to the cap.

## Positive direction

### Retaining both rows that miss the reserve

Use the [same scale and placements](CRAIG_DEPTH.md#a-missing-member-recurs) $n=k2^k$ with $k$ even and sufficiently large. Put $S=A\cup B$ of size $k$, $B=\{x\}$ and $A=S\setminus\{x\}$. A successful placement has no internal edge on $S$ and no row hits $S$ in just $x$. Let $Y$ count these placements, before any further restrictions. We have $\mathbb E Y\ge1/4$ and $\mathbb E Y^2\le16(\mathbb E Y)^2$.

Condition on success of one **specified** placement. Let $E$ consist of the exterior rows blank on $S$, and $V$ of the remaining exterior rows. We use the lower side of the fluctuation of $|E|$. It has distribution $\operatorname{Bin}(n-k,1/(2^k-1))$, of mean $k$ and variance asymptotic to $k$. Thus
$$
 k-2\sqrt{k}\le |E|\le k-\sqrt{k}
$$
has probability tending to $\delta=\Phi(-1)-\Phi(-2)>0$ by the binomial central limit theorem, where $\Phi$ is the standard normal distribution function. In the five-point completion one used the upper side to make every source see $E$. Here we need many rows missing $E$.

Fix a positive multiple $L$ of $d$ so that $L$ meets the demand on $A$ and $L/d$ meets each reserve demand. Split $A$ and $E$ each into $L$ nearly equal pieces by label order, assigning $L/d$ reserve pieces to each $C_i$. Choose a fixed positive $b$ at least the largest empty-membership demand.

**Target.** Take one vertex per piece and one for $x$. Add $b$ vertices of empty membership for each signature $(u,J)$ with $u\in\{0,1\}$ and $J$ a subset of the $2L$ pieces, $|J|\le L$, excluding the set of all $A$ pieces. Every vertex sees every signature vertex. The pieces and the mark see all reserve pieces, no core piece and no mark. Each signature vertex sees the pieces outside $J$, and sees the mark exactly when $u=1$.

The order is
$$
 2L+1+2b\left(\sum_{i=0}^L\binom{2L}{i}-1\right).
$$
Every required exterior row occurs by omitting just the pieces of the unwanted reserve colours. Every permitted signature hits a core piece. The target therefore realizes the exact support with all demands. The unit three-test case $d=L=b=1$ has seven points.

**Why the quotient occurs.** Condition further on the identity of $E$ in the stated interval. Rows in $V$ independently have uniform bits towards $S$ conditioned on hitting $A$. Edges to $E$ remain fresh. For each row in $V$ record its mark bit $u$ and the pieces $J$ missed. For $J$ not containing all core pieces, if $M$ is the sum of the sizes of its pieces, the signature probability is
$$
 \frac{2^{-1-M}}{1-2^{-|A|}}\prod_{G\notin J}(1-2^{-|G|}).
$$
Here $G$ ranges over pieces. The estimates below are uniform over the conditioned identities.

* For $|J|<L$, $M\le (1-1/L)k+O_L(1)$.
* For $|J|=L$ a possible list includes a reserve piece. Hence $M\le k-\sqrt{k}/L+O_L(1)$.
* For $|J|>L$, $M\ge (1+1/L)k-O_L(\sqrt{k})$.

Thus each required signature has expected count growing faster than any polynomial in $k$, and the total expected count of forbidden signatures tends to zero. The number of signatures is fixed. The binomial variance bound and a union bound show that with probability tending to one each required signature occurs at least $bk^3$ times and no forbidden one occurs.

Split each such class into $b$ nearly equal parts in label order. The $O(k)$ sources in $S\cup E$ see all reserve pieces with high probability by a union bound, since their edges into $E$ are still fresh and each piece has size asymptotic to $k/L$. No column of $V$ has yet been used. The chance that some row misses some final signature part is at most $n$ times the fixed number of parts times $2^{-k^3}$. All other required hits and misses are enforced by the recorded signatures and the definition of $E$. This gives a surjective bounded morphism to the fixed target.

Let $Z$ count placements satisfying the interval and completing in this way. Then $\mathbb E Z\ge(\delta-o(1))\mathbb E Y$ and $\mathbb E Z^2\le\mathbb E Y^2$. Consequently $\liminf\Pr(Z>0)\ge\delta^2/16$ along this sequence. No independence between completions of different placements is assumed.

### Deleting both rows that miss the reserve

For the other extreme take $k+\sqrt k\le |E|\le k+2\sqrt k$, whose conditional probability has the same limit $\delta$. Use the preceding target with only $|J|<L$. Every exterior row meeting a nonempty subset of the reserve colours still occurs, because we can omit just the pieces of all unwanted colours. For $|J|<L$ the missing weight $M$ is at most $(1-1/L)k+O_L(\sqrt k)$. For $|J|\ge L$ every possible list contains a reserve piece, so $M\ge k+\sqrt k/L-O_L(1)$. The same argument gives the same positive lower bound. At unit demands with one reserve colour this gives the five-point target.

## Exactly one exterior row missing the reserve

Write $u_*$ for the prescribed mark bit on that row. The difficulty is that a large number of points missing $E$ would almost certainly produce both bits. Instead, arrange for a fixed positive number of such points and give each its own vertex in the quotient.

### A specified blank count

Let $k=2^h$, $t=k+h$, $n=k2^k=2^t$, with $h\to\infty$. Let $Y_t$ count successful placements with $|E|=t$. Write $q=2^k$, $r_0=q-1$, $P=r_0^{n-k}/q^n$, $\mu=\mathbb E Y$ and $\mu_t=\mathbb E Y_t$. Then
$$
 \mu=k\Pr(\operatorname{Bin}(n,1/q)=k)\sim\sqrt{k/(2\pi)},\qquad
 \mu_t=\mu\Pr(\operatorname{Bin}(n-k,1/r_0)=t)\to 1/(2\pi).
$$
Indeed both binomials have mean $k$. At $j=k$ or $k+h$ the ratio of either point probability to $e^{-k}k^j/j!$ is $1+o(1)$ by expanding the falling factorial and the avoidance power, with error $O(k^2/(n-k))$ in the logarithm. Stirling gives the estimate at $k$, and $\prod_{i=1}^h k/(k+i)\to1$.

The previous constant-factor bound for $\mathbb E Y^2$ would lose a factor of order $k$. We show directly
$$
 \mathbb E Y_t^2\le \mu_t+\mu_t^2+o(1).
$$
Identical placements contribute $\mu_t$. For disjoint column sets the two events, including the blank counts, are independent, contributing at most $\mu_t^2$. For all other pairs discard both blank-count restrictions. Use the [pair estimates](CRAIG_DEPTH.md#a-missing-member-recurs) with $j$ common columns, $l=k-j$ and $J$ the joint success probability.

* For $1\le j\le k/2$, $J\le4\,2^{j^2}P^2$. The proportion of second sets with overlap $j$ is at most $(k^2/n)^j$ by a union bound over the common points. The sum is bounded by $4\mu^2\sum_{j\ge1}(k^2 2^{k/2}/n)^j=o(1)$.
* For $k/2<j<k$, $J\le P/(2^j r_0)^l$. At most $k(kn)^l$ second placements have this overlap with a specified first placement. The sum is bounded by $\mu k\sum_{l\ge1}(kn/(2^{k/2}r_0))^l=o(1)$.
* For the same set with a different mark, $J/P=(1-1/r_0)^{n-k}\le e^{-k}$, giving at most $\mu k e^{-k}$.

In particular any further completion event of conditional probability bounded below uniformly for each specified placement retains a positive lower bound on the probability of existence. For its count $Z$, we have $\mathbb E Z\ge c\mu_t$ for some $c>0$, $Z\le Y_t$, and $\Pr(Z>0)\ge(\mathbb E Z)^2/\mathbb E Y_t^2$.

### Exceptional points and the fixed target

Fix such a placement and the identity of $E$. Let $W$ be the points of $V$ missing $E$. Conditional on the data so far, $|W|$ has law $\operatorname{Bin}(n-k-t,1/n)$. The mark bits of these points are independent fair bits. Choose a fixed $r\ge1$ meeting the exceptional row demand and large enough that $L=2^r$ meets the demand on $A$ and $\lfloor L/d\rfloor$ meets every reserve demand. The event $|W|=r$ with every mark bit equal to $u_*$ has probability tending to $e^{-1}2^{-r}/r!$. Order $W$ by labels.

Use the following target, with all choices independent of $k$.

* Keep $x$ and the $r$ members of $W$ as individual vertices. Use $L$ core pieces and $L$ reserve pieces, indexed separately by the $r$-bit words. Assign the reserve pieces cyclically to the $d$ colours. Distinguish the reserve piece with word zero.
* The pieces and $x$ see all reserve pieces, no core piece and no mark. A piece sees the points of $W$ in its word. The mark sees all of $W$. Every member of $W$ sees all core pieces and all of $W$, no reserve piece, and the mark according to $u_*$.
* Add $b$ vertices for each signature consisting of a mark bit, an arbitrary word on $W$ and a set $J$ of missed pieces. Allow $|J|<L$, and also $|J|=L$ when $J$ contains both kinds of piece and omits the distinguished reserve piece from the list of misses. Signature vertices see the pieces outside $J$, the mark and $W$ according to their bits. Every vertex sees every signature vertex. Both $W$ and the signature vertices have empty membership.

Every signature hits both core and reserve. Omitting all pieces of just the unwanted reserve colours always uses fewer than $L$ misses for a nonempty desired subset. Hence exactly the required rows occur with sufficient multiplicities. When $r=b=d=1$, seven lists $J$ are allowed, each with four choices of bits. With the six other vertices the order is 34, for either value of $u_*$. The separate [minimum-order argument](RESERVE_ORDER.md) gives a matching lower bound and a formula for arbitrary exceptional demand.

### Realizing the target

Condition further on the identities of $W$ and their prescribed mark bits. Columns in $W$ are still fresh. Require $x$ and $W$ to see all of $W$, an event of probability $2^{-r(r+1)}$. Partition $A$ and $E$ by their words on $W$. The two vectors of sizes are independent multinomials with equal cell probabilities $1/L$ and totals $k-1$ and $t$ respectively.

Require each core size to differ from $(k-1)/L$ by at most $\sqrt k$. Require each **nondistinguished** reserve size minus $t/L$ to lie between $-4L\sqrt k$ and $-3L\sqrt k$. These simultaneous events have probability bounded below independently of $k$. Indeed the centered vectors scaled by $\sqrt k$ converge by the multivariate central limit theorem to independent Gaussians with positive densities on the respective zero-sum hyperplanes. Each prescribed region has nonempty relative interior there. The distinguished size absorbs the remaining deviation. All pieces have size $k/L+O_L(\sqrt k)$.

For a row in $V\setminus W$ the bits on $A$ and $E$ are now independent uniform nonzero words on each, and the bits on $x$ and $W$ are independent fair bits. The rows are independent because the partition used only the $A$ and $E$ sources on columns $W$. Thus for a possible signature its probability equals
$$
 \frac{2^{-r-1-M}}{(1-2^{-|A|})(1-2^{-|E|})}
       \prod_{G\notin J}(1-2^{-|G|}).
$$
Here $M$ counts the points in the missed pieces. Missing all of either kind is impossible. At $|J|=L$ the list is therefore mixed. If the distinguished piece is absent from $J$, the reserve deviation is at most $-3L\sqrt k$. If present, it is at least $3L\sqrt k$ by summing over the complementary reserve pieces. This dominates the core deviations of magnitude at most $L\sqrt k$ and the $O(\log k)$ shift of the means. For other cardinalities the leading term $|J|k/L$ decides the sign. Thus allowed signatures have $M\le k-\sqrt k$ and forbidden possible signatures have $M\ge k+\sqrt k$ for large $k$.

The same variance and union bounds as before yield at least $bk^3$ points per allowed signature and no forbidden one with conditional probability tending to one. The sources in $S\cup E$ see all reserve pieces with high probability, since the test defining $W$ used only sources in $V$. The $r$ sources in $W$ see every core piece with high probability, since their core words are uniform nonzero and independent of the partition. Finally split each signature into $b$ parts as before. Columns in $V\setminus W$ are still fresh, so every source sees every part with high probability. The map to the target is a surjective bounded morphism. Applying the specified-count second moment above proves the positive image claim.

## Checks and scope

Run `python experiments/verify_reserve_support.py` to replay the two necessary conditions and run the finite tests. The tests include all six renamings of the three tests and 42 targets on each side of the fluctuation, for $1\le L\le6$, all divisors $d$ of $L$, and $1\le b\le3$. The [critical-case audit](../experiments/reserve_critical.py) checks 36 further targets with $r=1,2$, both choices of the exceptional bit, $1\le d\le 2^r$ and $1\le b\le3$. It independently compares the signature lists with integer piece weights, and enumerates all frames through order four at a specified placement to check the joint counts of blanks, exceptions and mark hits. The set of universal signature destinations is implicit in the representation. These calculations do not test limiting probabilities.

For more than one reserve colour this note keeps all exterior rows hitting a nonempty subset of them. The [two-colour extension](RESERVE_SPLIT.md) treats all exterior deletions for two colours. The [general criterion](RESERVE_MASKS.md) allows arbitrary reserve overlaps and exterior deletions at any fixed test count. Both extensions use hand probability arguments.
