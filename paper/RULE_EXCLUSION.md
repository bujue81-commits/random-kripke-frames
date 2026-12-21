# Excluding three-letter rules by removing impossible rows

**Status.** Sections 1–3 state unconditional Lean results. The identification of the integer lists with the earlier boundary, and the coverage counts in Section 5, are Python calculations. Section 4 gives an alternative hand argument for a result now [proved in Lean](CROSS_PAIRS.md). The [general FMP](ALMOST_SURE_FMP.md) remains open.

Use the independent fair directed model with loops. A rule allows rows $(M,H)$ of membership and successor hit masks. A valuation realizes it when all its rows are allowed. For three letters of weights $1,2,4$ use bit $8M+H$. The event of realization is failure of $\neg U g$ on nonempty frames. The exclusion $\neg\Box\Box g$ has the same meaning on frames with every pair connected in two steps.

## 1. A disjoint pair with simultaneous misses

**Theorem** (`fair_no_loose_pair` in [LooseCycleLimit](../RandomKripke/LooseCycleLimit.lean)). With probability tending to one there are no nonempty disjoint $A,B$ such that neither sends edges to the other and every exterior vertex hits both or misses both. Vertices in $A$ or $B$ may also miss both.

For comparison the strict condition requires that the vertices missing $B$ be exactly $A$ and those missing $A$ be exactly $B$. This is a [missed cycle](../RandomKripke/MissedCycleLimit.lean) of length two. The comparison below is made **for fixed sets before summing**, since small probability of existence alone gives no bound on the expected count.

First, on the event `logRegular 1` from the [logarithmic extension theorem](LOG_OPERANDS.md), both sizes $a,b$ are at least $\ell-2h-8$ for $\ell=\lfloor\log_2 n\rfloor$ and $h=\lfloor\log_2\ell\rfloor$. Indeed if $a+2$ fits in the extension width $\ell-2h-7$, choose $u\in A,v\in B$. Request a vertex $z$ with $u\to z\to v$ missing all of $A$. Neither $A$ nor $B$ can contain $z$, contradicting the exterior condition. Exchange the sets for the other bound.

Put $p=2^a-1$, $q=2^b-1$. For fixed disjoint sets, count the allowed bit strings into $A\cup B$ on each row.

| Location | Strict | Simultaneous misses allowed |
|---|---:|---:|
| $A$ | $p$ | $p+1$ |
| $B$ | $q$ | $q+1$ |
| Exterior | $pq$ | $pq+1$ |

For large $n$ the lower bounds give $p\ge2a$, $q\ge2b$, $pq\ge2n$. Each of the three products of relaxed counts is at most twice its strict counterpart since $(s+1)^j\le 2s^j$ for $s\ge2j>0$. Thus the cost is at most eight. See `loose_count_list` and `loose_compare` in [LooseCycleCount](../RandomKripke/LooseCycleCount.lean). Exact conditional bit counts justify multiplying along the rows.

For each integer $D\ge1$ set $T=4D^2+2D$. For $n\ge T2^T$, the previous two-cycle first moment, using `witness_bound` and `fibre_sum`, now bounds the probability of any relaxed pair satisfying the three size inequalities by $8(192/D)^2$. Intersect with `logRegular 1` and take $D$ arbitrarily large. This proof needs no assumption on the distribution of a pair chosen after inspection of the graph.

## 2. A uniform exclusion test

Let $U$ be the union of all memberships. On `logRegular 3`, every valuation has a vertex with row $(K,U)$ such that **every** hit mask contains $K$. For each present letter select a vertex carrying it. For each letter missed somewhere select a vertex missing it. Use `fan_request` to find a vertex pointing to all vertices of the first list and receiving edges from all vertices of the second. This gives `total_row` in [RuleExclusion](../RandomKripke/RuleExclusion.lean).

Try every allowed $(K,U)$ and perform these steps.

1. Keep rows with $M,H\subseteq U$ and $K\subseteq H$.
2. Sweep through $J=1,\ldots,7$. If some $i\in J$ has no remaining supplier row with $i\in M\subseteq J$, delete every row with $H=J$. Repeat the sweep four times. Every actual hit has a successor supplying it, so actual rows survive each deletion. Soundness holds after any number of sweeps.
3. Reject the choice if $(K,U)$ disappeared. Also reject it if some letter belongs to a vertex exactly when that vertex misses the letter, as determined by **all** remaining rows. On a nonempty graph this forces a nonempty kernel, excluded with high probability by `fair_missed_cycle` at length one.
4. If the first two letters belong to $U$, reject when the rows force the disjoint pair of Section 1 on these letters.

The [bit masks](../RandomKripke/RulePrune.lean) implement these tests. Their semantic implications are kernel checked. The last test uses one ordered choice of letters. Permuting letters before applying a test is also sound. The filter is sufficient for exclusion. An unrejected choice need not admit a valuation.

**Uniform conclusion.** With probability tending to one, every code for which all choices are rejected has no realization (`fair_all_excluded`). Each such code has no witness on a fixed positive image, by pullback (`excluded_no_image`). The [179 listed integers](../RandomKripke/ExcludedThree.lean) are distinct and all pass the exclusion test. The simultaneous conclusion includes every subrule (`fair_excluded_three`). For example `residual_27` settles `0f1b1d89025b301e` with rows `1234/45/01346/1/037/0234/0134/0123`. The two one-letter cases left by the supplier test give kernels. The full case has $K=4$ and forces the pair of Section 1.

## 3. Eight representatives reduce to five tables

Suppose $t\subseteq r$ and the rows remaining for **each** unrejected choice for $r$ are contained in $t$. Then, with probability tending to one, $r$ and $t$ agree on every valuation of the sample. They also agree on each valuation of any fixed positive image. For the latter assertion pull a realizing valuation back along a surjective bounded morphism and reflect the resulting rows. See `fair_prune_iff`, `positive_prune_iff` and `eight_reductions_check` in [PrunedThree](../RandomKripke/PrunedThree.lean). Intersecting both sides with any further row restriction preserves the equivalence.

| Earlier representative | Reduced rule | Allowed hits by membership |
|---|---|---|
| `0abf0b8f02fb00ba` | `00b5018500f100b0` | `457/-/04567/-/027/0/02457/-` |
| `0e0fcfaf020a00de` | `0001c1a1000000d0` | `467/-/-/-/057/067/0/-` |
| `1f1b1d89125b300e`, `1f1b1d89135b3106`, `1f1b1f8b125b300c`, `1f1b1f8b135b3104` | `1010108010503000` | `-/45/46/4/7/4/4/4` |
| `2faf0e6f04000cbe` | `0181004100000090` | `47/-/-/-/06/-/07/0` |
| `6e0e4fef020a00de` | `200001a100000090` | `47/-/-/-/057/0/-/5` |

**A common nine-row case.** [CrossRule](../RandomKripke/CrossRule.lean) proves that on `logRegular 3`, the middle reduced rule is realizable iff there are nonempty $A,B$ with no edges in either direction between them and every exterior vertex hitting both. Here an intersection is allowed. Every point in a realization hits the third letter $C$. A $C$-point in $A\cup B$ misses both, so it has a $C$-successor outside the union. Hence an exterior vertex exists and supplies hits of both letters. Conversely, take $C$ to be the exterior. Each $x$ hits $C$ by taking a common successor of $x$, a point of $A$ and a point of $B$. This gives the permitted rows. The result `fair_cross_reduction` transfers the equivalence to all four representatives. The [overlap theorem](CROSS_PAIRS.md) excludes all four.

## 4. Cross absences with overlap

**Unconditional result.** [Lean](../RandomKripke/CrossLimit.lean) proves the probability of the pair in `cross_iff` tends to zero. This excludes the four rules reducing to `1010108010503000`, including their subrules. The [formal proof](CROSS_PAIRS.md) sums binomial and telescoping bounds over all sizes. The following alternative argument using an upper cutoff and Poisson masses remains a hand proof awaiting review.

Write $a=|A|$, $b=|B|$, $z=|A\cap B|$, $x=a-z$, $y=b-z$, $s=a+b-z$, $q_j=2^{-j}$ and $L=\log_2 n$. Equal sets form a kernel. Disjoint sets are covered by Section 1. For the remaining pairs $z\ge1$ and $x+y\ge1$.

**Restricting sizes.** By symmetry let $a\le b$. There is $v\in B\setminus A$. The extension request $u\to w\to v$ with $u\in A$ and $w$ missing $A$ still works. The edge to $v$ puts $w$ outside $A$, and the edge from $u$ puts it outside $B$. Hence $a,b\ge m=\ell-2h-8$ with high probability, using the same floors as in Section 1. With high probability both are also at most $d=\lceil L^4\rceil$. Otherwise there is an empty directed rectangle of size $m$ by $d$, whose sides may overlap. The union bound is

$$
\binom nm\binom nd 2^{-md}\le n^m(en2^{-m}/d)^d=o(1)
$$

since $n2^{-m}=O(L^2)$. In the rest of the argument we sum **unconditional** expectations over these deterministic size ranges.

**Exact expectation.** The mean number of ordered pairs of the specified sizes satisfying the conditions is
$$
E_{a,b,z}=\binom na\binom az\binom{n-a}{b-z}
  2^{-2ab+z^2}\left(1-q_a-q_b+2^z q_a q_b\right)^{n-s}.
$$
The two forbidden rectangles overlap on the $z$ by $z$ square, including its diagonal. Exterior rows use disjoint fresh bits. This formula also holds for $z=0$ and $A=B$.

**Smaller intersections** $1\le z\le 4L/5$. Compare with
$$
W_{a,b}=\binom na\binom nb 2^{-2ab}(1-q_a)^{n-b}(1-q_b)^{n-a}.
$$
This is the product of the binomial masses at $b$ for parameter $q_a$ and at $a$ for parameter $q_b$, both with $n$ trials. Its sum over positive $a,b$ tends to zero. Indeed choose $t$ by $t2^t\le n<(t+1)2^{t+1}$. For each fixed integer $D\ge1$ and $t\ge4D^2+2D$, [bin_envelope and cost_sum](../RandomKripke/CycleEnvelope.lean) give
$$
W_{a,b}\le (8/D)^2 f(a)f(b),\qquad
f(i)=2^{-|t-i|}(1+|t-i|)^2,\qquad \sum_{i=0}^n f(i)\le24.
$$

The combinatorial ratio is the probability that a uniform $b$-set intersects a fixed $a$-set in exactly $z$ points. It is at most $\binom az(b/n)^z$ by selecting $z$ common elements. The ratio of the exterior factors is at most
$$
(1-q_a)^{-x}(1-q_b)^{-y}
  \exp\!\left(\frac{n 2^z q_a q_b}{(1-q_a)(1-q_b)}\right)=1+o(1)
$$
uniformly, since $q_a,q_b=O(L^2/n)$ and $a,b\le d$. Including the shared square yields
$$
E_{a,b,z}\le (1+o(1))W_{a,b}(d^2 n^{-1/5})^z .
$$
The sum over $z$ is geometric and the total contribution vanishes.

**Larger intersections** $z>4L/5$. Put $j=\min(x,y)$ and $\lambda=n2^{-z}$. Every exterior vertex must hit the smaller set. The exterior probability is at most
$$
\exp(-(n-s)2^{-z-j})\le (1+o(1))\exp(-\lambda 2^{-j}),
$$
uniformly since $s\le2d$. Use $n^{z+x+y}/(z!x!y!)$ for the number of choices. Then
$$
\begin{aligned}
E_{a,b,z}
 &\le (1+o(1))\frac{\lambda^z e^{-\lambda 2^{-j}}}{z!}
      \frac{(n2^{-2z})^{x+y}2^{-2xy}}{x!y!}\\
 &\le (1+o(1))\, 2^{zj+(L-2z)(x+y)}
 \le (1+o(1))\,2^{-(L/5)(x+y)} .
\end{aligned}
$$
The middle inequality uses the Poisson mass at $z$ with mean $\lambda 2^{-j}$ bounded by one. The last uses $j\le(x+y)/2$. There are at most $(d+1)^3$ triples, and $x+y\ge1$. This proves the claimed vanishing bound. The hand argument deals with exterior vertices required to hit both sets. It does not cover simultaneous exterior misses when the sets overlap.

## 5. Verification and remaining cases

Run from the repository root with Python 3.11+ and Lean 4.36.0.

```sh
python -X utf8 experiments/verify_cross.py
```

The [driver](../experiments/verify_cross.py) compiles the dependency chain, checks statement types and proof dependencies, runs `leanchecker --fresh` and then the [Python audit](../experiments/rule_exclusion.py). The Lean proofs of the list and the eight reductions use kernel computation. No asymptotic conclusion depends on Python.

**Finite calculation.** The audit starts with the earlier [900 representatives](../experiments/results/three_letter_residual.txt). It implements pruning directly with sets and rechecks the result by simultaneous deletions to a fixed point. Both versions exclude exactly the 179 listed codes. With the disjoint-pair check disabled, 175 are excluded. All 179 have both earlier flags zero. Under letter permutations they give 1,061 distinct labelled maxima. Their downward closures contain **7,831,363,411,776** distinct rules in union, including the empty rule. The count uses complements and [avoiding](../experiments/profile_rules.py) to avoid double-counting. The audit also checks the exact expectation numerator of Section 4 by exhaustive enumeration through three vertices.

[Adding the four overlap cases](../experiments/cross_exclusion.py) gives 183 representatives and 1,085 distinct labelled maxima. The union of their downward closures has **7,836,185,812,800** distinct rules. Lean proves [the simultaneous exclusion](../RandomKripke/CrossExclusion.lean) before letter permutations. The coverage counts are finite calculations.

Of the 188 earlier representatives with both flags zero, 183 have formal exclusions and one has the [formal eight-point witness](SHADOW_FRAMES.md). The following four have hand probability arguments awaiting independent review.

| Representative | Proposed limit of realization probability | Lean result |
|---|---:|---|
| `0abf0b8f02fb00ba` | 1 | [Common six-point witness](MARKED_SIX.md#5-a-mark-outside-an-independent-set) |
| `0e0fcfaf020a00de` | 1 | [Same witness with another valuation](MARKED_SIX.md#5-a-mark-outside-an-independent-set) |
| `2faf0e6f04000cbe` | 0 | [Necessary projection](SEVEN_PROJECTION.md) |
| `6e0e4fef020a00de` | 1 | [Six-point witness](MARKED_SIX.md#1-the-finite-witness) |

The flags record earlier hand classifications and play no role in the proofs. This is a list of maximal cases relative to an earlier collection of positive certificates. A positive realization of a maximum gives no automatic conclusion for a smaller rule.
