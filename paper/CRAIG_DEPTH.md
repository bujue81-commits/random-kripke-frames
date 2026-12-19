# Craig interpolation fails at depth two in the almost sure modal logic

**Both counterexamples and the depth lower bounds are unconditional in Lean.** Section 5 proves the asymmetric case directly by counting missing singleton traces. The unrestricted finite model property remains open here.

## 1. Statement

Write $L$ for the almost sure logic of the uniform distribution on all binary relations on $[n]$, with loops allowed. Membership means that the probability of frame validity tends to one. On a frame, validity quantifies over every valuation and every point. We consider both the basic modal language and its extension with the universal modality $U$.

Use [Craig interpolation for implications](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=144). Given $A\to B\in L$, an interpolant is a formula $I$ using only letters common to $A$ and $B$, such that $A\to I$ and $I\to B$ belong to $L$. The repository uses atoms, negation, conjunction, diamond and optionally $U$, with Boolean abbreviations. We require a nonempty common alphabet when stating the positive results, so constants can be written using a common letter. The negative example has exactly one common letter. Allowing primitive Boolean constants would not affect it.

**Theorem.** In the basic language the minimum of $\max(\operatorname{depth} A,\operatorname{depth} B)$ for failure of Craig interpolation with a nonempty common alphabet is **two**. At this minimum both sides must have depth two. The specific implication below has no interpolant even if $U$ is allowed and the interpolant's depth is unrestricted. Thus the extended logic also fails Craig interpolation.

| Depths of the two basic sides, in either order | Conclusion for implications in $L$ | Verification |
|---|---|---|
| $0,d$ for any $d$ | A propositional interpolant exists | Lean |
| $1,1$ or $1,2$ | An interpolant of depth at most one exists | Lean |
| $2,2$ | There is a failure with three letters in total | Lean |
| $1,3$ | There is also an asymmetric failure | Lean |

The positive rows do not require any bound on the number of letters. The depth-zero row allows $U$ on the unrestricted side as well. Depth throughout this table means ordinary basic modal depth. We do not extend the basic depth convention to global operators of zero cost.

This is a different question from [disjoint-variable disjunction](PHASE_SEPARATION.md#8-logical-consequences). At depth two an almost surely valid disjunction with disjoint alphabets always has an almost surely valid disjunct. Sharing a single letter allows a failure of interpolation at that very depth.

## 2. A small implication and its exact frame condition

Use the shared letter $p$ and private letters $q,r$. Put
$$
\begin{aligned}
 A &= \Diamond\Box(p\lor q)\ \land\ \Diamond\Box(p\lor\neg q),\\
 B &= \neg\big(\Diamond\Box(\neg p\lor r)\ \land\
                      \Diamond\Box(\neg p\lor\neg r)\big).
\end{aligned}
$$

**Frame correspondence.** A frame validates $A\to B$ if and only if every four successors $i,j,k,l$ of any one point $x$ have a common successor. Repetitions are allowed. The common successor need not be a successor of $x$.

If $A$ holds, take witnesses $i,j$. Every common successor of $i,j$ satisfies $p$, since otherwise it would satisfy both $q$ and $\neg q$. If $B$ fails, witnesses $k,l$ similarly force $\neg p$ on their common successors. A successor shared by all four is impossible.

Conversely, given a failing tuple, write $R(i)$ for the set of successors of $i$. Give $p$ the set $R(i)\cap R(j)$, $q$ the set $R(i)$ and $r$ the set $R(k)$. The first two successors witness $A$ at $x$. The set of $p$ points is disjoint from $R(k)\cap R(l)$, so the last two witness failure of $B$ there.

The probability of a failure is at most $n^4(1-2^{-4})^n$ even if we drop the requirement of a common predecessor. For a fixed tuple the trials indexed by the target of the edges use disjoint bits, and repetitions only increase the success probability. Thus $A\to B\in L$. The [Lean proof](../RandomKripke/CraigDepth.lean) verifies the exact correspondence and derives membership via the already formalized [transfer of extension-frame validities](../RandomKripke/CentreTransfer.lean).

## 3. Why no formula in the common letter can intervene

Start with two points $u,v$ with no edges between them or to themselves. For every $I,O\subseteq\{u,v\}$ add a point $c_{I,O}$. A point of $I$ sends an edge to this new point, which sends an edge to each point of $O$. There are no other old-to-new or new-to-old edges. The sixteen new points form a complete reflexive subframe. This is the 18-point [profile frame](../RandomKripke/ProfileFrame.lean) of the original empty relation. With probability tending to one the random frame maps onto it by a surjective bounded morphism. Hence **every** member of $L$ holds on this frame, including formulas using $U$.

Let $C=R(u)\cap R(v)$. Use two pointed models on this same frame.

| Model | $p$ | Private letter | Distinguished point | Fact |
|---|---|---|---|---|
| Left | $C$ | $q=R(u)$ | $c_{\{u,v\},\{u,v\}}$ | $A$ holds |
| Right | complement of $C$ | $r=R(u)$ | $c_{\varnothing,\{u,v\}}$ | $B$ fails |

In both models the distinguished point satisfies $p$ and sees $u,v$. These two successors give the witnesses in the last column. In each model **every point has both a $p$ successor and a $\neg p$ successor**. For an old point use incoming sets $\{u,v\}$ and the singleton of that old point. New points see all new points. This verifies the claim for either choice of the truth set of $p$.

After forgetting private letters, each model maps onto the same complete reflexive two-point frame by the truth value of $p$. Both distinguished points map to the same point. Thus every formula in $p$ has the same truth value at the two distinguished points, by induction or by pullback along the maps. Surjectivity handles $U$. Any interpolant would have to hold on the left and fail on the right, a contradiction.

In particular no finite model property assumption is used. A single fixed finite frame validating the entire almost sure theory suffices for this argument. The frame validates $A\to B$ under every valuation. It witnesses failure of the proposed **factorization** of that implication through the common alphabet, using two different valuations and points.

The file [`CraigDepth.lean`](../RandomKripke/CraigDepth.lean) proves `craig_syntax`, `craig_correspondence`, `craig_valid`, `craig_no_interpolant` and `no_craig_property`. In `craigProperty u` the flag selects the basic or extended language. The theorem `craig_no_interpolant` quantifies over the full syntax even for the basic input pair.

## 4. Sharpness and positive results

The [Lean proof](../RandomKripke/ShallowInterpolation.lean) treats the case of one propositional side and the mixed depths one and two.

### A propositional side

Suppose $A$ is propositional. Let $I$ be the disjunction of the descriptions of all common-letter assignments extendible to a truth assignment for $A$. Empty disjunctions and conjunctions can use the common letter to express false and true. Then $A\to I$ is a tautology. At a point satisfying $I$ choose values for the letters private to $A$ to make $A$ true there. This does not change $B$ anywhere. On any frame validating $A\to B$ it follows that $I\to B$ holds. The other case follows by contraposition. This proof allows arbitrary nesting on the unrestricted side.

### A side of depth one

Assume $A,B$ are basic, the depth of $A$ is at most one and that of $B$ at most two. A centre is a point seeing, and seen by, every point. We use the following consequence of [the earlier shallow results](../RandomKripke/DepthTwo.lean), formalized as `shallow_point_iff` together with [`shallow_centre_valid`](../RandomKripke/PhaseSeparation.lean). For basic depth at most two, membership in $L$ is equivalent to validity on every finite frame having a centre.

Let $J$ be the common alphabet. The shared information at a point consists of its own $J$-valuation and the **set** of $J$-valuations attained among its successors. It has a depth-one description using literals at the point and signed diamonds of the full Boolean descriptions on $J$. There are only finitely many descriptions.

Take the disjunction of the descriptions occurring at points satisfying $A$ on finite centred frames. Call it $I$. The implication $A\to I$ belongs to $L$. We show that no pointed finite centred countermodel of $B$ can share this information with a pointed finite centred model of $A$. This proves $I\to B\in L$.

Suppose otherwise. Write $x$ in $(X,R)$ for the first point and $y$ in $(Y,T)$ for the second. Duplicate the second model as follows.

1. Take $(\{\ast\}\sqcup X)\times Y$ with a fresh symbol $\ast$ and distinguished point $z=(\ast,y)$. Every point other than $z$ sees every copy of each of its second coordinate's successors.
2. From $z$ allow exactly the successors $(u,v)$ with $xRu$, $yTv$ and matching $J$-valuations at $u,v$. Each successor of $x$ or $y$ has a match. Projection onto $Y$ is still a surjective bounded morphism. The separate copy $\ast$ avoids constraints from a loop at $y$.
3. If $d$ is a centre of $Y$, choose a matching successor $c$ of $x$ for $d$, possible because $yTd$. Then $(c,d)$ is a centre of the new frame, including the required edge from $z$.
4. Pull back the entire valuation of the letters of $B$ from $Y$. Use the first coordinate's original values for the letters private to $A$, interpreting $\ast$ by $x$. Both the root valuation and the set of successor valuations on the alphabet of $A$ agree with those at $x$. Thus $A$ holds at $z$, while the projection preserves failure of $B$.

This contradicts validity of $A\to B$ on centred frames. When the depth-one side is the consequent, use contraposition and negate the resulting interpolant. The formal theorem `small_side_craig` gives a basic interpolant of depth at most one. The construction permits an arbitrary finite alphabet and any number of successors of the same shared type. The proof uses no assumption that the product of two arbitrary frames validating $L$ still validates $L$.

## 5. Another minimal pair of depths, one and three

The theorem `asymmetric_craig` in [AsymmetricCraig.lean](../RandomKripke/AsymmetricCraig.lean) includes syntax, validity and noninterpolation in one statement.

Put
$$
\begin{aligned}
 C &= \Diamond(p\land q)\land\Diamond(p\land\neg q),\\
 H &= ((p\lor r)\to\neg\Diamond(p\lor r))
       \land(\Diamond p\to\Diamond(r\land\neg p)),\\
 D &= \neg\Box\Box H.
\end{aligned}
$$
Here $C$ requires two different $p$ successors. On the two-step event, failure of $D$ anywhere means $H$ holds everywhere. The active set $S$ of points carrying $p$ or $r$ then has no internal edge, and no row meets $S$ in a singleton carrying $p$. Indeed a row hitting $p$ has to hit a different point carrying $r$ and not $p$.

### Validity of the implication

For a set $S$ call $x\in S$ missing if no source $z$ has $R(z)\cap S=\{x\}$. With high probability every independent set has at most one missing member ([TwoTraceLimit](../RandomKripke/TwoTraceLimit.lean), `fair_two_trace`). Indeed, for $2\le k\le n$, fix a $k$-set and two members. On these columns the $k$ internal rows are zero and each outside row avoids two words. Summing over sets and ordered pairs bounds the failure probability at size $k$ by
$$
 k^2\binom nk \frac{(2^k-2)^{n-k}}{(2^k)^n}
 = k^2 2^{-k}\Pr(\operatorname{Bin}(n,2^{1-k})=k)
 \le k^2 2^{-k}.
$$
The summable tail is uniform in $n$. For each fixed cutoff the extension property supplies every singleton trace on every smaller set with high probability. Lean uses the exact integer [row counts](../RandomKripke/TwoTraceCount.lean) and a telescoping tail bound. If $C$ holds and $D$ fails on a two-step frame, the two distinct $p$ successors would both be missing in the independent active set. This proves $C\to D\in L$.

### The exact criterion for an interpolant

[SingletonInterpolation](../RandomKripke/SingletonInterpolation.lean) proves that an interpolant exists **if and only if** with high probability every independent set has *no* missing member. For sufficiency use $I=\Diamond p$. The same argument as above now needs only one $p$ successor.

Conversely, suppose $I$ is an interpolant. On the 18-point frame of Section 3 assign $p=\{u,v\}$ and $q=\{u\}$. At a new point seeing both old points, $C$ holds, hence so does $I$. After forgetting $q$ the model maps onto three states. State 2 carries $p$, state 1 sees $p$, and state 0 does neither. Every state sees 0 and 1, and just state 1 sees 2. The designated point maps to 1.

Now consider any sample with the two-point extension property and validating $I\to D$. Suppose $x$ is missing in an independent $S$. Assign $p=\{x\}$ and $r=S\setminus\{x\}$. The rule $H$ holds everywhere, so $D$ fails everywhere. Map $x$ to 2, points seeing $x$ to 1, and the rest to 0. The loop at $x$ is absent. From each $z$ the extension property supplies a fresh successor seeing $x$ and one missing $x$, by prescribing edges on $\{z,x\}$. This gives a surjective bounded morphism to the same three-state model. Thus $I$ holds at points mapped to 1, contradicting $I\to D$. Both properties imposed on the sample hold with high probability. This proves necessity even for $I$ containing the universal modality.

### A missing member recurs

Take $k=2m>0$, $8k^4\le 2^m$ and $n=k2^k$. These sizes are unbounded. Write $Y$ for the number of pairs $(S,x)$ with $|S|=k$, $S$ independent and $x$ missing in $S$. We prove
$$
 \mathbb E Y\ge 1/4,\qquad \mathbb E Y^2\le 16(\mathbb E Y)^2.
$$
Hence $\Pr(Y>0)\ge 1/16$ by Cauchy–Schwarz. The criterion rules out every interpolant. The proof needs no assertion about the limiting distribution of $Y$.

Put $q=2^k$, $r_0=q-1$, $L_k=k\binom nk$, and let $P=r_0^{n-k}/q^n$ denote the success probability of one pair. By [SingletonMean](../RandomKripke/SingletonMean.lean),
$$
 \mathbb E Y=L_kP=k\Pr(\operatorname{Bin}(n,1/q)=k).
$$
The binomial has mean and mode $k$. At least half its mass lies below $2k$ by Markov's inequality. Bounding these $2k$ terms by the modal mass gives the first inequality.

Fix one placement $(S,x)$ and write $J$ for the joint success probability with a second placement $(T,y)$. Set $j=|S\cap T|$, $d=k-j$, $h=2^d$ and $t=n-k-d$. There are $B_j=\binom{k}{j}\binom{n-k}{d}$ choices for $T$. On the union of the columns there are $qh$ words per row. A shared source has only the zero word. Each of the $2d$ exclusive sources has at most $h$ choices. In each outside row the two forbidden cylinders have $h$ words each, with intersection of size at most one. Thus, with $O=qh-2h+1$,
$$
 J\le h^{2d}O^t/(qh)^n,\qquad
 h^j r_0^d(hr_0)^t J\le O^t P.
$$
See [SingletonOverlap](../RandomKripke/SingletonOverlap.lean) and [SingletonRatios](../RandomKripke/SingletonRatios.lean).

* **Small intersections, $j\le m$.** We have $q^{2d}\le 2r_0^{2d}$ and $(qO)^t\le 2(hr_0^2)^t$. Both follow from $(b+c)^a\le2b^a$ for $2ac\le b$, using $qO\le hr_0^2+q$, $t\le kq$, $h\ge 8k$ and $q\le2r_0$ for the second. Therefore $J\le4(2^j)^jP^2$. For $j>0$, $k B_j(2^j)^j\le\binom nk$ by the adjacent binomial ratios and $k^3 2^j\le n-k$. The sum over all $T,y$ at this $j$ is at most $4L_kP^2/k$. At $j=0$ the bound is $4L_kP^2$.
* **Large proper intersections, $m<j<k$.** Dropping exterior tests gives $J\le P/(2^j r_0)^d$. The size condition gives $k^2B_j\le k^2(k(n-k))^d\le(2^j r_0)^d$. The sum at this $j$ is at most $P/k\le4L_kP^2/k$.
* **Same set, $j=k$.** The identical mark contributes $P$. For a different mark the exact probability is $(q-2)^{n-k}/q^n$. Since $n-k=kr_0$, the sum over these other marks is at most $P$ by $(a+1)b^a\le(b+1)^{a+1}$ with $a=n-k$, $b=q-2$. Thus the class contributes at most $2P\le8L_kP^2$.

The [class enumeration](../RandomKripke/SingletonClasses.lean), [size inequalities](../RandomKripke/SingletonSizes.lean) and [summation](../RandomKripke/SingletonSecond.lean) give at most $16L_kP^2$ for the fixed placement. Summing over the $L_k$ first placements proves the second inequality. [AsymmetricCraig](../RandomKripke/AsymmetricCraig.lean) combines these bounds, the recurrence event, the exact interpolation criterion and the validity theorem.

### Completing a five-point image

The [original reduction](../RandomKripke/MultiplicityBridge.lean) gives a second proof of noninterpolation if the frame $T_1$ from [the odd-index construction](PHASE_SEPARATION.md#7-explicit-finite-counterframes) is a positive image. We now prove that hypothesis in [MarkFivePositive](../RandomKripke/MarkFivePositive.lean). For arbitrarily large $n$ the probability of a surjective bounded morphism onto this fixed frame is at least $1/2048$. This suffices for validity of the whole almost sure theory on it. The stronger statements about subsequential limits in the odd-index construction remain separate.

Choose positive integers $c,m$ in addition to the conditions of the moment proof, with
$$
 4(8c)^2+8c\le k,\qquad 8k\le 2^c.
$$
For instance take $m=512c^2$, $k=2m$ for sufficiently large $c$. The proof of existence uses only integer polynomial and exponential inequalities.

Fix a placement $(S,x)$ **before** sampling. Given its success, let $E$ consist of the points outside $S$ whose rows are blank on $S$. Call the placement ready if every source sees $E$. On the three-point extension event every ready placement yields the following quotient.

| State | Fibre | Successors |
|---|---|---|
| 0 | $S\setminus\{x\}$ | 1, 3, 4 |
| 1 | $E$ | 1, 3, 4 |
| 2 | $\{x\}$ | 1, 3, 4 |
| 3 | Sources hitting the core $S\setminus\{x\}$ but missing $x$ | 0, 1, 3, 4 |
| 4 | Sources hitting $x$ | 0, 1, 2, 3, 4 |

Indeed every row seeing $x$ hits the core too. Fix any core member $y$. For each $z$ prescribe a fresh successor of $z$ that sees $y$ and either sees or misses $x$, using the set $\{z,x,y\}$ with duplicates removed. This supplies states 3 and 4 to every source. Readiness supplies state 1. All remaining requirements follow from the definitions of the fibres, including their nonemptiness. See [CompletionMap](../RandomKripke/CompletionMap.lean).

Conditioned on success, each exterior row independently admits $q-1$ equally likely words, one blank. Thus $|E|$ has law $\operatorname{Bin}(N,1/(q-1))$ for $N=n-k=k(q-1)$. Its mean is exactly $k$. Write $B_i$ for its point probabilities and $b=q-2$. The adjacent ratio $(i+1)b B_{i+1}=(N-i)B_i$ gives $B_{k-1-i}\le B_{k+i}$ for $0\le i<k$. The first comparison uses the mode. The induction step uses
$$
 (k-i)(k+i)b^2\le (kb+i+1)(kb-i+1).
$$
Consequently at most half the mass is below $k$. The binomial bound in [MissedBinomial](../RandomKripke/MissedBinomial.lean) with block size $8c$ gives $8c B_k\le2$. Since $k$ is a mode, the next $c$ terms starting at $k$ cost at most $1/4$. This leaves probability at least $1/4$ for $|E|\ge k+c$ ([CompletionTail](../RandomKripke/CompletionTail.lean)).

Once $E$ is fixed, all columns in $E$ remain fresh. For $|E|\ge k+c$ the probability of some row missing $E$ is at most $n2^{-k-c}\le1/8$. Hence each placement has ready probability at least $P/8$. The Lean proof [counts each split](../RandomKripke/CompletionCount.lean) and [sums failure bounds](../RandomKripke/CompletionMean.lean) without division. For $Z$ the number of ready placements, $\mathbb E Z\ge\mathbb E Y/8$ and $\mathbb E Z^2\le\mathbb E Y^2$. Cauchy–Schwarz gives $\Pr(Z>0)\ge 1/1024$. Removing failures of the three-point extension event costs less than $1/2048$ for sufficiently large $n$. This argument never conditions on a successful placement selected after inspecting the sample.

This last example shows why the mixed upper bound in Section 4 stops at depth two on the other side. It also rules out a uniform consequence of $C$ obtained by forgetting $q$, in the following sense. No formula $I(p)$ with $C\to I\in L$ can imply every consequence of $C$ that omits $q$ and may mention other fresh letters. The particular consequence $D(p,r)$ already blocks this. Contraposition gives the reversed pair of depths.

## 6. Reproduction

The full replay uses Lean 4.36.0 and Python 3.11 or newer. Run from the repository root or the extracted review directory.

```sh
python experiments/verify_craig_depth.py --replay
python experiments/craig_depth.py
python experiments/craig_depth.py --certificate
python experiments/two_trace_weight.py
```

The [replay driver](../experiments/verify_craig_depth.py) checks theorem types, proof dependencies and fresh kernel replay. The [finite checker](../experiments/craig_depth.py) reconstructs both pairs, four projections, and the valuations and points witnessing truth of the antecedent and failure of the consequent. It compares the implication from Section 2 with the four-successor condition on all 512 three-point relations, of which 272 validate the implication. Its [JSON certificate](../experiments/results/craig_depth.json) uses zero-based indices and adjacency lists. Basic boxes and Boolean abbreviations are expanded into prefix syntax. In the asymmetric example the checker simplifies double negations. The finite comparisons are independent checks of the examples. The depth-two theorem and the depth lower bound are kernel-checked for all formulas in their stated domains.

The [trace audit](../experiments/two_trace_weight.py) compares both placement moments and the ready counts with exhaustive enumeration through order four. It also computes exact moments for four larger samples outside the sufficient size condition. These finite tests are independent of the Lean proof.
