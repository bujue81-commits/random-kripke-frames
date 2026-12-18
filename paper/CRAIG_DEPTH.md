# Craig interpolation fails at depth two in the almost sure modal logic

**The main result is unconditional in Lean.** The examples in Sections 1–4 use no assumptions from the handwritten probability classifications. Section 5 gives an additional asymmetric example with two separate probability inputs. The unrestricted finite model property remains open here.

## 1. Statement

Write $L$ for the almost sure logic of the uniform distribution on all binary relations on $[n]$, with loops allowed. Membership means that the probability of frame validity tends to one. On a frame, validity quantifies over every valuation and every point. We consider both the basic modal language and its extension with the universal modality $U$.

Use [Craig interpolation for implications](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=144). Given $A\to B\in L$, an interpolant is a formula $I$ using only letters common to $A$ and $B$, such that $A\to I$ and $I\to B$ belong to $L$. The repository uses atoms, negation, conjunction, diamond and optionally $U$, with Boolean abbreviations. We require a nonempty common alphabet when stating the positive results, so constants can be written using a common letter. The negative example has exactly one common letter. Allowing primitive Boolean constants would not affect it.

**Theorem.** In the basic language the minimum of $\max(\operatorname{depth} A,\operatorname{depth} B)$ for failure of Craig interpolation with a nonempty common alphabet is **two**. At this minimum both sides must have depth two. The specific implication below has no interpolant even if $U$ is allowed and the interpolant's depth is unrestricted. Thus the extended logic also fails Craig interpolation.

| Depths of the two basic sides, in either order | Conclusion for implications in $L$ | Verification |
|---|---|---|
| $0,d$ for any $d$ | A propositional interpolant exists | Lean |
| $1,1$ or $1,2$ | An interpolant of depth at most one exists | Lean |
| $2,2$ | There is a failure with three letters in total | Lean |
| $1,3$ | There is also an asymmetric failure | Lean reduction and hand probability proofs |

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

**Status.** The logical reduction and finite maps are formalized in [`MultiplicityBridge.lean`](../RandomKripke/MultiplicityBridge.lean). The two probability inputs in this section have handwritten proofs. None of the main depth-two results relies on them.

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

**First probability input.** With high probability for every independent $S$ at most one of its points is missing as a singleton trace on $S$. For $s=|S|\ge2$, choose two points of $S$ and forbid their two singleton words outside $S$. Put $\lambda=n2^{-s}$. A union bound gives
$$
 \binom ns \binom s2 2^{-s^2}(1-2^{1-s})^{n-s}
     \le C_0 s^2\frac{\lambda^s e^{-2\lambda}}{s!}
     \le C_0 s^2 2^{-s}.
$$
The last inequality uses a Poisson point mass of mean $2\lambda$. The constant absorbs $e^{s2^{1-s}}$. For fixed $s$ the middle expression tends to zero. Dominated convergence proves the input, called `twoTraceProperty` in Lean. Together with two-step reachability it proves $C\to D\in L$ via `mark_valid`. This argument concerns frame validity and permits the assignment to be chosen from the sample.

**Second probability input.** The five-point frame $T_1$ from [the odd-index construction, Section 7](PHASE_SEPARATION.md#7-explicit-finite-counterframes) is a positive image. For this application only the case $a=1$ along the high-probability subsequence is needed. Its rows, in order $0,\ldots,4$, are

| Point | Successors |
|---|---|
| 0, 1, 2 | 1, 3, 4 |
| 3 | 0, 1, 3, 4 |
| 4 | 0, 1, 2, 3, 4 |

On this frame set $p=\{2\}$ and $r=\{0\}$. The rule $H$ holds everywhere, so $D$ fails at point 4. On the 18-point frame of Section 3 set $p=\{u,v\}$ and $q=\{u\}$. Then $C$ holds at any new point with both old points as successors.

Both pointed models agree on every formula in $p$, even with $U$. The common quotient has three states $0,1,2$. Only state 2 carries $p$. Every state sees 0 and 1, and only state 1 sees 2. Map a $p$ point to 2, any point seeing $p$ to 1 and the remaining points to 0. These rules do not conflict in either model. The maps are surjective bounded morphisms and both distinguished points map to 1. The first model on $T_1$ validates all of $L$ by the second probability input. The profile frame does so by `profile_valid`. Thus no interpolant exists, formalized as `copies_no_interpolant` given positivity of the five-point image.

This last example shows why the mixed upper bound in Section 4 stops at depth two on the other side. It also rules out a uniform consequence of $C$ obtained by forgetting $q$, in the following sense. No formula $I(p)$ with $C\to I\in L$ can imply every consequence of $C$ that omits $q$ and may mention other fresh letters. The particular consequence $D(p,r)$ already blocks this. Contraposition gives the reversed pair of depths.

## 6. Reproduction

The full replay uses Lean 4.36.0 and Python 3.11 or newer. Run from the repository root or the extracted review directory.

```sh
python experiments/verify_craig_depth.py --replay
python experiments/craig_depth.py
python experiments/craig_depth.py --certificate
```

The [replay driver](../experiments/verify_craig_depth.py) checks theorem types, proof dependencies and fresh kernel replay. The [finite checker](../experiments/craig_depth.py) reconstructs both pairs, four projections, and the valuations and points witnessing truth of the antecedent and failure of the consequent. It compares the implication from Section 2 with the four-successor condition on all 512 three-point relations, of which 272 validate the implication. Its [JSON certificate](../experiments/results/craig_depth.json) uses zero-based indices and adjacency lists. Basic boxes and Boolean abbreviations are expanded into prefix syntax. In the asymmetric example the checker simplifies double negations. The finite comparisons are independent checks of the examples. The depth-two theorem and the depth lower bound are kernel-checked for all formulas in their stated domains.
