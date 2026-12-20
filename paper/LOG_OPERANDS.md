# A logarithmic threshold for diamond operands

**Status.** The probability theorems, the rule criterion and the sharp five-point example below are unconditional Lean results for independent fair directed edges, including loops. Sections 5 and 6 include finite Python calculations and comparisons with earlier hand classifications. The general [finite model property](ALMOST_SURE_FMP.md) remains open.

## 1. A zero-one law with a size restriction

Fix a formula $a$, allowing the universal modality. Expand local boxes by duality. List the operands $T_1,\ldots,T_d$ of all local diamonds in $a$. The list may repeat entries. Every listed $\Diamond T_i$ must occur in $a$. Operands may be nested, and their truth sets $P_i$ can overlap. Under each valuation on the $n$-point sample put

$$
\ell=\lfloor\log_2 n\rfloor,\quad h=\lfloor\log_2\ell\rfloor,\quad
m=\ell-2h-6-d,\quad r=2(\ell+1)+1,
$$

$$
B=m+dr,\qquad b=m-2d,\qquad
S=\bigcup_{i:\ |P_i|\le B}P_i.
$$

Use natural subtraction truncated at zero and $\operatorname{log2}(0)=0$. Each point of $S$ counts once, even if it is also in a larger set. Call a failure **light** if $|S|\le b$. Let $E_n$ be the event that some valuation and point give a light failure. The valuation can depend on every edge of the sample.

Given a relation $D$ on $s$ old points, let $H(D)$ retain $D$ and add one point for each pair of subsets of old points specifying incoming and outgoing old neighbours. The new points form a complete directed graph with loops. Put $M=2^{|\mathrm{parts}(a)|}$, counting subformula occurrences.

**Theorem.** The following conditions are equivalent.

1. $\limsup_n\Pr(E_n)>0$.
2. Some $H(D)$ refutes $a$.
3. Some $H(D)$ with $s\le M$ refutes $a$.
4. $\Pr(E_n)\to1$.

In the positive case a fixed counterframe of order at most $M+4^M$ validates the whole almost sure logic and receives a surjective bounded morphism from the sample with probability tending to one. With high probability there is a light failure with $|S|\le M$, and there is a failure on the formula's alphabet stable by round $M+4^M$ of [successor-class refinement](ALMOST_SURE_FMP.md#a-criterion-using-only-valuations-on-the-sample). The witnesses may differ. In the other case $\Pr(E_n)\to0$.

See [LogTransfer](../RandomKripke/LogTransfer.lean), `profile_of_light`, `compact_counterframe` and `compact_stable_failure`, and [ProfileSizes](../RandomKripke/ProfileSizes.lean), `bounded_failure_of_profile`, `light_failure_iff` and `light_zero_one`.

**Consequence for FMP.** If a formula has no finite positive counterimage, then for each fixed operand list, with high probability **every** failure has $|S|>b$. For $d>0$ at least one operand then has size between $(b+1)/d$ and $B$. This follows by summing the sizes of the small sets. The restriction concerns the union at a specified cutoff. Some operands may still be much larger. On samples validating $a$ the universal assertion is vacuous.

By `fmp_iff_log_mass` the FMP in either language is equivalent to obtaining a stable failure at a fixed round with positive upper limiting probability just for formulas outside the almost sure logic whose light failures are negligible for every such list. These formulas are valid on all profile frames. The zero-one law only concerns $E_n$. The probability of an unrestricted failure need not be controlled by this argument.

## 2. Why light failures can be compressed

**Uniform extensions.** [LogExtensions](../RandomKripke/LogExtensions.lean) proves `fair_log_regular`. With high probability the following hold simultaneously.

* For any $A\subseteq F$ with $|A|=d$ and $|F|=m$, any outgoing pattern on $F$ occurs at some $z\notin F$ receiving edges from all of $A$.
* Every directed $r$ by $r$ rectangle contains an edge. Its row and column sets may overlap.

For a fixed request the $n-m$ trials use disjoint edge sets. Each costs $m+d$ bits. The two failure probabilities are bounded respectively by

$$
n^{d+m}2^m(1-2^{-(m+d)})^{n-m},\qquad n^{2r}2^{-r^2}.
$$

The integer bounds in Lean give at most $2^{-\ell}$ each for all sufficiently large $n$. Only a fixed number of incoming bits are needed. This asymmetry gives the leading coefficient one in the bound on $|S|$.

**Compatibility.** Put $L=\{i:|P_i|>B\}$, $M_x=\{i:x\in P_i\}$, $H_x=\{i:x\text{ has a successor in }P_i\}$ and $K=\bigcap_x H_x$. Work on a regular sample with $|S|+2d\le m$. The [simultaneous assignment criterion](INDEPENDENT_TESTS.md#2-exact-simultaneous-copying-on-profile-frames) has two requirements.

1. For any set $O$ of vertices find $z$ with $M_z\subseteq L\cap K$ and $H_z=L\cup\bigcup_{x\in O}M_x$. For each test missed somewhere choose one source missing it. Include these sources in $A$. Include in $F$ the sources, $S$, and one representative outside $S$ from each large test. Pad the lists to the prescribed sizes. On $S$ select exactly $O\cap S$ as outgoing neighbours and select all remaining points of $F$. The resulting $z$ is outside $S$. Its incoming edges from the chosen sources exclude membership in any test missed somewhere.
2. For each $i\in L$ find $y\in P_i$ with $M_y\subseteq L\subseteq H_y$. Each large test is missed by fewer than $r$ sources, by the rectangle property. Excluding these sources for all large tests and excluding $S$ removes at most $dr+m$ points. At least one suitable member remains.

The construction works for all families of sets on the same sample. See [LogOperands](../RandomKripke/LogOperands.lean), `separated_compatible` and `fair_log_compatible`.

**Compression.** Identify points agreeing on all subformulas of $a$. Put an edge between classes if there is an edge between some representatives. Induction preserves all subformula truths. At a diamond, agreement on the diamond itself handles a change of source representative. At the universal box use surjectivity. The list condition ensures agreement on each membership and hit. Both compatibility clauses therefore descend to this quotient of order at most $M$. [TestAssignments](../RandomKripke/TestAssignments.lean) supplies labels for all new profile points preserving these hits. Copying the letters according to the labels preserves $a$ and the failure on the old part. This proves 1 implies 3, since positive upper limiting probability provides a regular sample with a light failure.

**Pullback.** Conversely fix any $H(D)$ refuting $a$. The map in [ProfileFrame](../RandomKripke/ProfileFrame.lean), `profile_image_with_fibres`, embeds the $s$ old points and maps all other vertices by their two incidence vectors. With high probability each new fibre has more than $B$ members. Indeed put $t=\ell^2$. For every list of $s$ parameters and every list of $t$ exceptions including those parameters, request a realization outside the exceptions with the two specified vectors and a prescribed absent loop. The probability of any failure is at most

$$
n^{s+t}2^{2s}(1-2^{-(2s+1)})^{n-t}=o(1).
$$

Eventually $s+B\le t$. A small fibre could be covered by the exception list, contradicting the request. Every pulled-back test occurring at a new point is therefore large. All small tests together occupy at most the $s$ old vertices, eventually at most $b$. This proves 2 implies 4. The bounded image and stabilization conclusions follow by pulling back from the bounded profile.

## 3. A sharp example

[LogSharp](../RandomKripke/LogSharp.lean) defines `traceExclusion` to forbid a pair of disjoint sets $A,B$ with

$$
 B\ne\varnothing,\qquad (A\cup B)^2\cap R=\varnothing,\qquad
 \forall x\ (\Diamond B(x)\to\Diamond A(x)).
$$

Here $\Diamond B(x)$ means that $x$ has a successor in $B$. The only diamond operands are the two letters. Every profile validates the exclusion. No new point can belong to the independent union because it has a loop. An old $b_0\in B$ would allow a new point whose only old successor is $b_0$, contradicting the implication.

By `trace_log_band`, with high probability every failure satisfies

$$
 \ell-2h-12 < |A\cup B|\le\ell+1.
$$

For the lower bound use Section 1. For the upper bound an independent square of side $\ell+2$ has probability at most $n^{\ell+2}2^{-(\ell+2)^2}$ after the union bound. The failures recur. The frame `markFive` has successor masks $26,26,26,27,31$ in order from vertex 0, with bit $j$ indicating successor $j$. Take $A=\{0\}$ and $B=\{2\}$. This [fixed image](../RandomKripke/MarkFivePositive.lean) occurs with positive upper limiting probability. Thus no leading coefficient above one holds uniformly for recurrent failures valid on all profiles.

**Minimum order and round.** In a positive image every ordered pair is connected in exactly two steps. An incoming edge to a point in $B$ forces a point in $A$ and an exterior source hitting both. An exterior source missing both must also exist, since otherwise the independent union is a kernel, excluded by `fair_missed_cycle` at length one. The [mark coverage lemma](../RandomKripke/ReserveSupport.lean) supplies an exterior source hitting $A$ alone. These are five distinct points. The displayed frame attains the bound. The initial letter partition there has three classes, splitting into five at round one. A stable failure at round zero with positive upper limiting probability would yield an image of order at most four, since two letters give at most four colours. Hence the exact threshold for a recurrent stable failure is round one. See `trace_exclusion_sharp` and `trace_stable_threshold`. This example satisfies the logarithmic obstruction while admitting a finite counterimage.

## 4. A finite test for local rules

A rule $g$ allows a collection of rows $(M,H)$ on $d$ bits. A valuation realizes the rule when $(M_x,H_x)$ is allowed at every vertex. It need not use every allowed row. Equivalently it refutes $\neg U g$ on a nonempty sample. For any letter count [ProfileRules](../RandomKripke/ProfileRules.lean) works directly with $d$ membership sets and the corresponding hits.

**Criterion.** Choose a family $\mathcal U$ of masks closed under unions, including the empty union. Choose $L\in\mathcal U$ and $K\subseteq L$. Call an allowed row eligible if $M,H\in\mathcal U$ and $K\subseteq H$. Require all three conditions.

1. For every $J\in\mathcal U$ and $i\in J$ there is an eligible row with $i\in M\subseteq J$.
2. For every $i\in L$ there is an eligible row with $i\in M\subseteq L\subseteq H$.
3. For every $J\in\mathcal U$ there is an eligible row with $M\subseteq K$ and $H=L\cup J$.

Existence of such a choice is equivalent both to realization on a profile and to positive upper limiting probability of realization with $|S|\le b$. In the positive case the latter probability tends to one. The profile needs at most $4^d$ **old** vertices. See `profile_rule_iff`, `light_rule_iff`, `light_of_profile_rule` and `profile_of_accepts`.

For necessity take a compatible realization, available by the large-fibre argument and uniform extensions. Use the family of unions of membership masks, the compatibility mask $L$, and $K=L\cap\bigcap_x H_x$. Each actual row is eligible. Supply of each bit follows from the definition of the family. The other two conditions follow from compatibility. Conversely give each eligible row one old point and draw $x\to y$ iff $M_y\subseteq H_x$. Condition 1 realizes the required hit sets exactly. The last two conditions give compatibility since the union of the memberships of any old subset belongs to $\mathcal U$. Apply the simultaneous assignment theorem.

**Four three-letter rules.** The five-point example can be expressed without an explicit nonemptiness clause. Take the three letters in bit order $C,A,B$ and two Boolean constants $u,v$. Require at every point

$$
\Diamond C,\quad \neg(A\land B),\quad
 (A\lor B)\to\neg(\Diamond A\lor\Diamond B),\quad
 \Diamond B\to\Diamond A,\quad
 C\leftrightarrow(\Diamond B\lor(u\land A)\lor(v\land B)).
$$

On a nonempty frame satisfying the rule, some point lies in $C$. If it lies in $A\cup B$, one of its successors lies in $C$ outside that union. A $C$-point outside the union sees $B$, so the pair of Section 3 exists. Conversely on a two-step universal frame given such a pair, define $C$ by the last equivalence. A two-step path from each source to a fixed member of $B$ witnesses $\Diamond C$. Thus every choice of the flags gives the same existence question on nonempty two-step universal frames. Each rule is impossible on a profile and has minimum positive image order five. See `trace_rule_iff` and `trace_rule_sharp`. Identifying these rules up to permutation with the computed additional minima below is a finite check.

## 5. Finite calculations and certificates

Run from the repository root with Lean 4.36.0, leanchecker and Python 3.11 or later.

```sh
python -X utf8 experiments/verify_log_operands.py
```

The driver builds the Std-only dependency chain, checks theorem signatures and dependencies, replays the kernel with `leanchecker --fresh`, then runs finite checks. [log_operands.py](../experiments/log_operands.py) checks the exact counts of 156 individual directed requests through three vertices and the five-point refinement. The [two-letter boundary](../experiments/results/log_operand_rules.txt) uses the codes of [Two-bit rules](TWO_BIT_RULES.md).

For an **exact** support use all the proposed rows. Every hit mask must be a union of membership masks. Apply the two compatibility clauses of Section 2 directly. Sufficiency follows by taking the canonical relation of Section 4. For necessity on a profile take $L$ to be the union of memberships on the new part. For each subset $O$ of the entire profile take the cell with all incoming old bits and outgoing old neighbours exactly the old members of $O$. Its hits are the requested union with $L$ and all points see it. The new points themselves supply the second clause. This finite argument justifies a separate two-letter check by upward closure from 25,165 exact supports. The support enumeration is in Python.

[profile_rules.py](../experiments/profile_rules.py) uses the three conditions in Section 4. For fixed $\mathcal U,L,K$ each requirement asks that the allowed rows intersect a specified set. A diagonal row $(M,M)$ already suffices on a complete frame. For the other minima discard the diagonals, branch on one row of an unmet requirement and remove all requirements met by that row. Prune supersets of known witnesses. Verify every resulting minimum by the exact-support test. For two letters both algorithms agree on all 65,536 rules.

| Letters | Minimal with a profile | Maximal without a profile | With a profile | Without a profile |
|---:|---:|---:|---:|---:|
| 1 | 2 | 1 | 12 | 4 |
| 2 | 13 | 7 | 63,328 | 2,208 |
| 3 | 1,695 | 5,128 | 18,445,996,192,523,829,248 | 747,881,185,722,368 |

The dual calculation finds minimal sets of forbidden rows meeting every positive minimum. Their complements are the maximal rules without a profile. Each such rule is checked against every template. To count rules avoiding all positive minima, split on a row. If forbidden, remove all minima using it. If allowed, erase that row from the requirements, removing redundant supersets. An empty requirement makes avoidance impossible. No remaining requirement leaves all remaining bits free. Memoize on active bits and restore the powers of two from disappearing bits. Repeating the count for forbidden rows avoiding the dual family gives the complementary total. These are exact integer counts from finite recursion, without looping over $2^{64}$ truth tables.

The [three-letter file](../experiments/results/three_letter_profiles.txt) lists the smallest hexadecimal representative under letter permutations. Bit $8M+H$ permits the row $(M,H)$, with bit zero least significant. There are 301 orbits of positive minima and 877 orbits of negative maxima for the profile criterion. Testing all $8^5$ valuations on `markFive` adds 24 minimal supports in four orbits, precisely the four flag rules up to renaming. They cover 333 of the 5,128 maxima in 57 orbits. The five-point image adds 1,693,674,921,984 allowed rules beyond profiles. The 746,187,510,800,384 remaining rules may have other positive images or be negligible. The maximal rules are a search aid. A positive realization of one of them gives no general conclusion about its subrules.

**Comparison with hand proofs.** The previous two-letter [hand classification](TWO_BIT_RULES.md) predicts 63,892 recurrent rules. Comparing its boundary to the computed profile boundary leaves 564 predicted recurrent rules without profiles, with 33 minimal ones. This last recurrence claim retains the assumptions of the earlier work. Neither the three-letter counts nor the Lean zero-one theorem uses that classification.

## 6. Fewer generators and the remaining three-letter rules

**Unconditional Lean reduction.** Choose a base mask $C$ and $k$ generator masks $F_i$, all on $d$ bits. For a $k$-bit mask $A$ set

$$
 f(A)=C\cup\bigcup_{i\in A} F_i,\qquad
 g_f(M,H)=g(f(M),f(H)).
$$

A valuation is generated by this choice when each membership mask belongs to the range of $f$. On a serial frame, a realization of $g$ generated by this choice exists if and only if $g_f$ is realizable. Choose one preimage of the membership at each vertex. The union of its successors' original memberships is the image under $f$ of the union of their chosen preimages. Seriality handles the constant $C$. Conversely apply $f$ pointwise to any realization of $g_f$.

Two-step universality holds with high probability. There are finitely many choices of $C,F$ for fixed $d,k$. Consequently the event that a realization using some $k$ generators exists has positive upper limiting probability iff this holds for one fixed inverse rule. Every positive image has a centre, hence is serial. A positive image realizing the inverse rule also realizes the original rule. See [RuleUnions](../RandomKripke/RuleUnions.lean), `generated_rule_iff`, `union_recurrence_iff` and `inverse_rule_image`.

**Conditional consequence.** If every recurrent $k$-letter rule has a positive image, then any recurrent realization event with $k$ generators gives a positive image of the original rule (`generated_rule_image`). The lower-arity hypothesis remains explicit. In particular, for a counterexample of least alphabet size, the probability of any realization with fewer generators would tend to zero. This is an unconditional event on the sample space.

**Sharp separation.** For the four rules of Section 4, two generators never suffice on a positive image. With high probability they also never suffice on a nonempty random sample. Indeed pick a point in $B$, a point $c$ hitting $B$, and a point in $A$ seen by $c$. Then $c$ carries just the letter $C$ of Section 4. Mark coverage supplies a point hitting $A$ but missing $B$. It carries no letters. The base is therefore empty. The separate $A$ and $B$ points require different generators by disjointness. Neither generator can supply the singleton mask at $c$. See `trace_no_two_image` and `trace_no_two_generators`. This shows the need for care when eliminating letters. On two-step universal frames the existence question reduces to a pair of sets as in Section 4, yet that reduction uses an extra diamond test to define $C$.

**Finite calculation.** Run `python -X utf8 experiments/rule_unions.py` separately. The [residual boundary](../experiments/results/three_letter_residual.txt) first combines the profile minima with all supports on `markFive` and removes redundant supersets. This gives 1,707 minima. Dualizing afresh gives 5,263 maximal remaining rules in 900 orbits. Of these, 468 rules in 80 orbits are newly maximal (column `new`). Simply deleting the 333 covered maxima from Section 5 would miss these.

**Hand classifications used for comparison only.** The last two columns and their interpretations use two earlier sources.

* `two` tests the images of the 46 [two-letter minima](TWO_BIT_RULES.md) under the 125 distinct maps $f$ from two letters to three. An independent check takes inverse rules and compares them with the 29 maximal predicted exclusions. This covers 4,142 of the 5,263 maxima, or 710 of 900 orbits.
* `small` enumerates three-letter valuations on the proposed positive targets with up to five vertices from the [small-frame census](FIVE_POINT_CENSUS_ZH.md). The one-point case is already covered by the profile test. It includes all five-point targets classified as oscillating. This covers 3,959 maxima in 680 orbits.

Together these two checks miss 1,112 maxima in 188 orbits. Combining all proposed positive supports and removing supersets gives 2,478 minima. Exactly 116,083,249,084,082 allowed rules avoid these minima, including negligible rules. The numbers record coverage of finite lists. Interpreting the extra certificates as positive images requires the earlier hand proofs. The 188 orbits are useful test cases only. A subrule of a covered maximum may still need a different argument.

The [sparse omission theorem](SHADOW_FRAMES.md) now gives a fixed eight-point image for the shortest of those 188 representatives. Lean proves that its 23-row rule is excluded on all profiles and realized with probability tending to one. The [separate finite search](SHADOW_FRAMES.md#6-reproduction-and-coverage) gives 702 explicit witnesses among the 900 representatives, including one among the 188.
