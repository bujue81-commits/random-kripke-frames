# Sparse omissions and a three-letter rule beyond profiles

**Status.** Sections 1–4 explain unconditional Lean proofs for independent fair directed edges, including loops. Section 5 is a hand reduction awaiting review. Section 6 reports finite computations. The [general finite model property](ALMOST_SURE_FMP.md) of $\mathrm{ML}_{as}$ remains open.

## 1. A family of fixed images

Fix $m\ge 1$ and a set $E$ of ordered pairs of core vertices $0,\ldots,m-1$. Write $e(J)=|E\cap(J\times J)|$, counting each missing loop once. Assume

$$
e(J)<2|J| \qquad (\varnothing\ne J\subseteq\{0,\ldots,m-1\}).
$$

Start with the complete directed frame on the core and $2m+1$ exterior vertices $*,o_i,p_i$ for $0\le i<m$, including all loops. Delete exactly the pairs in $E$ and the edges $o_i\to i$ and $i\to p_i$. Call this frame $F_E$.

**Theorem** (`fair_shadow` in [ShadowLimit](../RandomKripke/ShadowLimit.lean)). The probability that the $n$-point sample maps onto $F_E$ by a bounded morphism tends to one as $n\to\infty$. The same holds for each fixed bounded-morphic image of $F_E$ by `shadow_quotient_limit`. Thus these finite frames validate the whole almost sure logic by the [positive image criterion](ALMOST_SURE_FMP.md). Sparsity is a sufficient condition here.

A [profile frame](ALMOST_SURE_FMP.md#2-a-finite-frame-that-occurs-with-probability-tending-to-one) realizes every pair of incoming and outgoing patterns on a fixed set of old vertices. Here the core fibres have logarithmic size. A point outside them can miss one directed group without typically missing a second. This makes it possible to enforce the rule in Section 3, which fails on every profile.

## 2. Why the probability tends to one

Fix a positive integer $k$ and put $T=7k+1$. Write

$$
s=\left\lfloor\frac{\lfloor\log_2 n\rfloor}{6m-1}\right\rfloor,\quad
a=3ms,\qquad H=(6m-3)s,\qquad b=2^{H+s}.
$$

Give each of the $ma$ slots a separate pool of $b$ vertices, with $a$ slots per core group. Set aside another $a$ vertices as a reserve. For all sufficiently large $n$ there is room since $b\,2^s\le n$. A placement chooses one vertex per slot. Write $G_i$ for its $i$th group. There are $L=b^{ma}$ placements. The starting event is absence of every edge from $G_i$ to $G_j$ for $(i,j)\in E$. Its probability is $1/D$ where $D=2^{|E|a^2}$. Let $X$ count starts and $\mu=L/D$.

**Overlap.** Two placements share vertices only in matching slots. Let $u_i$ count matches in group $i$, with $j=\sum_i u_i$. In [ShadowOverlap](../RandomKripke/ShadowOverlap.lean), `shadowSparse` requires a duplicate-free list and $m e(J)\le (2m-1)|J|$ for every indicator of a subset. This is equivalent to Section 1 by integrality and $|J|\le m$. Apply it at each level $J_t=\{i:u_i>t\}$, for $0\le t<a$. The number of shared forced zeros satisfies

$$
\sum_{(i,l)\in E}u_i u_l
 \le a\sum_{(i,l)\in E}\min(u_i,u_l)
 =a\sum_t e(J_t)
 \le \frac{a(2m-1)}m j=Hj.
$$

Thus the joint probability is at most $2^{Hj}/D^2$. Given one placement, summing the overlap factor over the second costs at most $(b+2^H)^{ma}$, by allowing weight $2^H$ for the matching choice at each slot. For large $s$, $(T+1)ma\,2^H\le b$, so this is at most $(1+1/T)L$. In particular $\mathbb E X^2\le (1+1/T)\mu^2$.

**Completion.** Fix a placement and condition only on its start. The following three bounds use fresh edge bits for that placement. See [ShadowTrials](../RandomKripke/ShadowTrials.lean) and [ShadowCount](../RandomKripke/ShadowCount.lean).

1. Each $x\in G_i$ must hit every permitted $G_j$. The failure probability is at most $m^2a\,2^{-a}$.
2. For each exterior $y$ test $2m+1$ lines of $a$ bits each. For $o_i$ test edges from $y$ to $G_i$, for $p_i$ from $G_i$ to $y$, and for $*$ from $y$ to the reserve. For a fixed $y$ the lines are disjoint, even if $y$ belongs to the reserve. The probability that some $y$ has two entirely absent lines is at most $n(2m+1)^2 2^{-2a}$. Label $y$ by its unique absent line, or by $*$ if none is absent.
3. For each $x$ and exterior label $q$ that $x$ must reach, seek $y$ with $x\to y$ and the $q$ line absent at $y$. The only exemption is $q=p_i$ when $x\in G_i$. Exclude the groups, the reserve and $x$ from the candidates. Each trial prescribes $a+1$ distinct fresh bits. The exemption prevents a conflict with $x\to y$. For fixed $x,q$ the bits of different trials are disjoint. There are at least $n-ma-a-1\ge 2^{a+1}\cdot 2a$ candidates for large $s$. Hence the chance of no witness is at most $2^{-2a}$ by splitting into $2a$ blocks. The union bound gives $n(2m+1)2^{-2a}$.

Each bound is at most $1/T$ eventually, using $n\le 2^{(6m-1)(s+1)}$ and $2a=6ms$. When all requirements hold, the labels give exactly the successor images in $F_E$. A reserve vertex reaches every exterior label, and every core group is nonempty. This proves surjectivity as well (`shadow_map` in [ShadowFrame](../RandomKripke/ShadowFrame.lean)).

**Combining counts.** Let $Y$ count completed placements and $I$ indicate existence of a map. We have $0\le Y\le X$, $\mathbb E Y\ge(1-3/T)\mu$ and $2\mu Y\le Y^2+\mu^2 I$. Taking expectations gives $\Pr(I=0)\le 7/T<1/k$. Counting all completed placements avoids any conditional independence assumption after choosing a successful start. [ShadowMoments](../RandomKripke/ShadowMoments.lean) clears denominators and uses natural counts. `shadow_scale` verifies the room and error bounds for every sufficiently large sample size.

## 3. An eight-point image and five indispensable rows

Use letters $A,B,C$ of weights $1,2,4$. A row $(M,H)$ records membership and the union of successor memberships. Bit $8M+H$ in a rule permits this row. A valuation realizes the rule when all its rows are permitted. Among the [188 previously uncovered representatives](LOG_OPERANDS.md#6-fewer-generators-and-the-remaining-three-letter-rules), the shortest rule is `081d1b8f00513198`. For $M=0,\ldots,7$ its allowed hit digits are `347/045/046/-/01237/0134/0234/3`.

Take three core points $X,Y,Z$ and omit $XY,XZ,YX,YZ,ZZ$. The maximum numbers of omissions induced on one, two and three points are $1,2,5$. Merge $p_X,p_Y$ with $*$. These three points all have the full successor set. The projection from ten to eight points is a surjective bounded morphism. In the following order bit $j$ of the successor mask means that vertex $j$ is a successor, starting at zero.

| Point | Successor mask | $M$ | $H$ |
|---|---:|---:|---:|
| $X$ | 249 | 1 | 5 |
| $Y$ | 250 | 2 | 6 |
| $Z$ | 123 | 7 | 3 |
| $*$ | 255 | 0 | 7 |
| $o_X$ | 254 | 0 | 7 |
| $o_Y$ | 253 | 0 | 7 |
| $o_Z$ | 251 | 0 | 7 |
| $p_Z$ | 255 | 4 | 7 |

The support is `0800008000402080`. Any rule containing these five rows has a fixed positive image and is realized on the sample with probability tending to one. See `triangle_support_image` and `residual_23` in [ShadowEight](../RandomKripke/ShadowEight.lean). Equivalently the exclusion $\neg U g$ has a finite counterframe validating the entire almost sure logic. On frames with every ordered pair connected in exactly two steps, including this image and almost all samples, the basic exclusion $\neg\Box\Box g$ works as well. Eight is an upper bound on the order.

**Minimal support** (`triangle_minimal` in [ShadowMinimal](../RandomKripke/ShadowMinimal.lean)). For subrules of these five rows, positive upper limiting probability of realization is equivalent to retaining all five. To see necessity, work on a sample with signed extensions through three points and no `missedCycle` of length two. Both conditions hold with probability tending to one.

If there is no point carrying all three letters, then $A,B$ are disjoint. Each consists exactly of the points missing the other. Both are nonempty since every point hits $C$ and a point carrying only $C$ hits both $A,B$. This gives the forbidden cycle. So a point $z$ carrying all letters exists. It misses $C$ and hits $A,B$, forcing successors $x,y$ carrying only $A$, only $B$ respectively. Since $x$ hits $C$ and misses $B$, some point carries only $C$. A common successor of $x,y,z$ carries no letter. These are all five rows. The proof concerns subsets of the displayed support. It does not assert that every realization of the 23-row rule uses those five rows.

## 4. Every realization has logarithmic mass with high probability

[ShadowObstruction](../RandomKripke/ShadowObstruction.lean) proves `residual_no_profile` for the whole 23-row rule. Recall the [finite profile criterion](LOG_OPERANDS.md#4-a-finite-test-for-local-rules) with union family $\mathcal U$, $K\subseteq L\in\mathcal U$, and its supply, seed and safe rows. All eligible rows have $M,H\in\mathcal U$ and $K\subseteq H$.

* When $M\subseteq H$, the table forces $C\in H$ or $\{A,B\}\subseteq H$. Also $A\in M$ forbids $B\in H$, and $C\in M$ forces both $A,B$ in $H$. A seed for $A$ therefore prevents $L$ containing both $A,B$. The safe row with $H=L$ gives $C\in L$. A seed for $C$ now gives a hit set containing both $A,B$.
* If $A\in K$, use supply for $B$ inside that hit set. A row carrying $B$ and hitting $A$ must carry $C$, hit $B$ and miss $C$. Supplying $B$ inside this new hit set would require a row without $C$ carrying $B$ and hitting $A$, impossible. Interchanging $A,B$ also excludes $B$ from $K$.
* Each safe row has $M\subseteq K$ and $H=L\cup J$ for $J\in\mathcal U$. It hits $C$ and carries neither $A$ nor $B$. Its hit set therefore contains $A$ iff it contains $B$. Taking $J=\varnothing$ shows $L$ contains neither. Thus every $J$ pairs $A,B$. Supply for $A$ now gives a membership containing both, with hits including $A$ but excluding $C$. Supplying $A$ again inside those hits requires a membership containing both without $C$, which the table forbids.

By `residual_log_separation`, with probability tending to one the rule is realized **and every realizing valuation** has `logMass`. Explicitly, take $\ell=\lfloor\log_2 n\rfloor$ and $h=\lfloor\log_2\ell\rfloor$. For large $n$ the union of those letter sets of size at most $7\ell-2h$ has size greater than $\ell-2h-15$. Thus even when light realizations are negligible, unrestricted realizations can have probability tending to one and a fixed finite witness.

## 5. A bounded search within this family

**Hand reduction, awaiting review.** For a local rule on $d\ge1$ letters, realization on some $F_E$ satisfying Section 1 implies realization on one with

$$
1\le m\le 2^d-1+2d.
$$

This also tests realizations on quotients since they pull back. We give the reduction used by [shadow_search.py](../experiments/shadow_search.py). All unions below are bitwise unions of masks.

Suppose a realization is given. Let $B$ be the union of exterior memberships and $U$ the union of all memberships. Every $p_i$ and $*$ hits $U$. Vertex $o_i$ hits $B$ together with all core memberships except the one at $i$.

**Retaining core vertices.** Keep one representative of every distinct nonempty core membership $M$. Keep a second if there are at least two copies and $M$ has a bit absent from $B$ and all the other distinct core memberships. At most $d$ masks have such a private bit. For every retained $i$ the hit of $o_i$ is unchanged when computed with these retained memberships and $B$. A repeated mask reduced to one copy has no private bit, so omitting this copy loses nothing. For every discarded $i$ the original hit of $o_i$ was $U$.

Keep the original hit $H_i$ at each retained core vertex. Omit a retained core pair $(i,j)$ exactly when $M_j\not\subseteq H_i$. These omissions are a subset of the original induced omissions, so sparsity persists. Every bit originally supplied by a core successor is still supplied by a retained representative of its membership. No added edge contributes a bit outside $H_i$.

**Exterior memberships.** For retained $i$ set

$$
D_i=B\setminus H_i,\qquad K=B\setminus\bigcup_i D_i,\qquad
\mathcal C=\{M\subseteq K:g(M,U)\}.
$$

Core $i$ misses only $p_i$ among exterior vertices. Hence every bit of $D_i$ occurs there and nowhere else on the exterior. In particular the $D_i$ are pairwise disjoint. The full point and all $o_i$ carry subsets of $K$, and $p_i$ carries a mask between $D_i$ and $K\cup D_i$. All exterior memberships attached to discarded indices lie in $\mathcal C$, since they are visible to every retained core point and hit $U$. Also $\mathcal C$ is nonempty because of $*$.

The search enumerates retained masks and hits, $B$, and allowed labels for the retained $p_i,o_i$ with these restrictions and the specified hits. It checks that all exterior labels together with **all** masks in $\mathcal C$ have union $B$. For each retained $i$, it checks that the accessible core memberships and this exterior collection with $p_i$ left out have union $H_i$. The original choices pass since extra masks in $\mathcal C$ lie in every $H_i$. The preliminary check that memberships contained in $H_i$ together with $B\cap H_i$ supply $H_i$ follows from the same argument.

**Reconstruction.** Choose a base mask in $\mathcal C$ for $*$. Starting with its union with the chosen outgoing labels, keep an extra mask from $\mathcal C$ only when it supplies a new bit. This takes at most $d$ extra masks. For each add one core vertex with no omitted core pairs incident to it. Place the base mask on this vertex and its incoming tag, and the extra mask on its outgoing tag. If there would be no core, add one such vertex with the base mask everywhere. All new vertices hit $U$ since the base is also on $*$. The old outgoing tags keep their hits because the base is contained in $B$. The old cores see only additional bits already present in their prescribed hits. The union checks now give exactly the selected rows, proving sufficiency. The retained vertices and the added vertices give the claimed bound.

## 6. Reproduction and coverage

From the repository root, use Python 3.11+ with assertions enabled and the pinned Lean 4.36.0 toolchain.

```sh
python -X utf8 experiments/verify_shadow.py
python -X utf8 experiments/shadow_search.py
```

The [first driver](../experiments/verify_shadow.py) checks public statements, audits dependencies and replays `leanchecker --fresh`. It reports `Checked 839 Lean declarations in 87 modules.` This includes dependencies shared with earlier replays. The [finite checks](../experiments/shadow_rules.py) also verify the projection and row codes, test the overlap inequality on 8,280 vectors, and compare the five-row support up to permutation with the 188 representatives.

The second driver recomputes and checks the [certificate list](../experiments/results/three_letter_shadows.txt) for the [900 representatives](../experiments/results/three_letter_residual.txt) obtained after profiles and `markFive`. Each positive line records the rule, hexadecimal omission masks by core source, and membership digits in order of core vertices, all $o_i$, all $p_i$, then $*$. The search returns the first witness. For the 23-row rule it finds a different witness with five core points. Section 3 gives the smaller explicit construction.

| Earlier `two` flag | Earlier `small` flag | Representatives with a checked certificate |
|---:|---:|---:|
| 0 | 0 | 1 |
| 0 | 1 | 2 |
| 1 | 0 | 22 |
| 1 | 1 | 677 |
| | Total | 702 |

**Finite computation.** Each positive certificate is checked directly for induced sparsity and row inclusion on the actual graph. This verification uses neither the hand reduction in Section 5 nor the earlier hand classifications behind the two flags. The 702 checks are Python calculations. The probability theorem for any such certificate is formalized. The dash entries indicate that the search found no witness. Inferring exhaustion of this family uses Section 5. No inference about negligible realization follows from such a miss.

The unique new hit among the 188 representatives with both flags zero is the rule in Section 3. The [exclusion test](RULE_EXCLUSION.md) and [overlap theorem](CROSS_PAIRS.md) handle 183 of the 187 misses in this group, including the 27-row rule `0f1b1d89025b301e`. The other four have [proposed six-point witnesses](MARKED_SIX.md) or a [proposed exclusion](SEVEN_PROJECTION.md), with probability arguments awaiting independent review. These representatives are maximal for the earlier list of certificates. Covering a maximum need not cover all its subrules.
