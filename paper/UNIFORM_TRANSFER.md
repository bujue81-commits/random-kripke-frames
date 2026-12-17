# How many modal tests expose a finite random frame?

*Research draft for verification. Lean checks the finite characterization and a sufficient quantitative bound. The sharp asymptotic estimates in Sections 3–5 are hand proofs awaiting independent review.*

Consider an $n$-vertex relation $R$ with independent directed edges of fixed probability $0<p<1$, including independent loops. Let $B$ be a countable frame with the one-point extension property. We ask how complicated a formula must be to hold on $B$ under **every** valuation and fail on $R$ under **some** valuation. The formula may depend on $R$. This reverses the direction of the separation studied in [Missing edges](MISSING_EDGES_REVIEW.md).

## 1. Statement

Use propositional letters, Boolean operations and $\Diamond$, and optionally the universal modality $U$. Write $E=\neg U\neg$. Expand local boxes as $\neg\Diamond\neg$. A **local test** is a subformula $\Diamond a$. Count syntactically identical tests once, including nested tests. No cost is assigned to Boolean or global operations or to letters.

For a nonempty finite frame let $D_U$ and $D_K$ be the minimum number of distinct local tests in a separating formula in the two languages, respectively with and without $U$. Let $O_U$ be the minimum number of local diamond **occurrences** with $U$. An empty minimum is infinity. There is no restriction on the number of letters.

Set
$$
\lambda=\ln(1/p),\qquad L=\frac{\ln n}{\lambda},\qquad
\tau=L-\frac{2\ln L+\ln\lambda}{\lambda},\qquad
\delta=L^{-1/3}.
$$

**Theorem.** With probability tending to one, $D_U,D_K,O_U$ all lie in the same integer interval
$$
\big[\lfloor\tau-\delta\rfloor+1,\ \lceil\tau+\delta\rceil\big].
$$
For large $n$ this contains at most two consecutive integers. If $\tau$ stays more than $\delta$ from every integer, all three equal $\lceil\tau\rceil$ with high probability. The [follow-up note](TRANSFER_WINDOW.md) gives separate transition laws inside the rounding window and an explicit finite bound for the gap between the languages. We do not assert the same occurrence count in the basic language.

At $p=1/2$ the location is $\log_2 n-2\log_2\log_2 n-\log_2(\ln 2)$. A fixed formula valid on $B$ therefore transfers with high probability. The theorem controls *all* formulas up to the lower cutoff on one event, even with arbitrarily many letters.

## 2. An exact finite obstruction

An empty rectangle is a pair of nonempty sets $(A,H)$ with no edges from $H$ to $A$. They may intersect. Its support is $A\cup H$. Let $\rho(R)$ be the least number of such supports covering the vertex set. A centre connects in both directions to every vertex, itself included.

**Claim.** $D_U=\rho(R)\le\min(D_K,O_U)$ on every nonempty finite frame.

For a fixed valuation evaluate each distinct test $\Diamond a$ in the original relation. Write $A$ for the truth set of $a$ and $H$ for the set of vertices with no edge into $A$. Discard pairs with an empty side. If fewer than $\rho(R)$ tests were used, choose $c$ outside the remaining supports. Add all edges to and from $c$.

Every subformula retains its truth set, by induction. In the diamond step the operand is unchanged. An empty operand stays empty, and a test already true everywhere stays true. Otherwise $c\notin H$ means the enlarged row already had a hit, while $c\notin A$ makes the enlarged column irrelevant. The global step uses the unchanged domain. The completed finite frame has a centre, hence is a surjective bounded-morphic image of $B$. Validity on $B$ descends to it, so the original valuation cannot refute the formula.

For the converse take a cover of size $d$, using a fresh letter $p_i$ for each rectangle. The separating formula is
$$
\left(\bigwedge_{i=1}^d (E p_i\land E\neg\Diamond p_i)\right)
\ \longrightarrow\
E\bigwedge_{i=1}^d(\neg p_i\land\Diamond p_i).
$$
It uses $d$ distinct local tests. On $B$ choose a witness of each conjunct in the premise. A fresh vertex joined both ways to all these witnesses exists by extension. It hits every letter and belongs to none of them because every chosen missing row points to it. On $R$ interpret $p_i$ by $A_i$. Each $H_i$ witnesses the required failure. Every vertex is in some $A_i$ or some $H_i$, so the conclusion fails. A centre lies in no support. Conversely each noncentral vertex belongs to a singleton-by-singleton empty rectangle. This also settles the infinite case.

The finite image fact follows by [the explicit construction](../RandomKripke/CountableImages.lean). Necessity of a centre follows by taking a common two-way neighbour of one preimage per point. For context see [Goranko 2020, Proposition 3.5](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=13).

## 3. Lower bound for all covers

Take $d=\lfloor\tau-\delta\rfloor$. In particular $d=L+O(\ln L)$ and
$$
np^d\ge \lambda L^2 e^{\lambda\delta},\qquad np^d=O(L^2).
$$
Throughout, constants may depend on fixed $p$. Put $q=1-p$ and choose $C>2\lambda/\ln(1/q)$. With high probability no empty rectangle has both sides of size at least $r=\lceil CL\rceil$. Indeed the union bound for two $r$-subsets is $n^{2r}q^{r^2}=o(1)$. Intersections of the sides do not identify any two ordered pairs.

Suppose there is a cover of $s\le d$ rectangles on this event. Designate a smaller side in each, breaking ties arbitrarily. For a small side $A$ choose an anchor $a\in A$ and require $z\to a$. For a small side $H$ choose $h\in H$ and require $h\to z$. Either requirement excludes $z$ from the opposite side. We may instead choose two distinct anchors in the same small side and require **at least one** corresponding edge. A vertex passing all requirements must be in the union of the small sides if the cover exists.

Only anchor choices and directions enter the probability estimate. The unrecorded parts of the rectangles need no enumeration. For fixed anchors, test all vertices outside the anchor set. Different candidates use disjoint edge coordinates. Within a candidate, the success events are increasing functions of independent bits, so their intersection probability is at least the product, even when anchors repeat. To see this for two events, condition on the last bit and use induction. The covariance of their conditional means is $p(1-p)$ times the product of their nonnegative increments. Iterate the two-event bound.

Choose a fixed integer $J$ so large that
$$
\lambda(2-p)^J>\max\{2(C+1),8(\lambda+1)\}.
$$

* **Fewer than $J$ small sides have size greater than one.** Use one anchor per side. The small union has size at most $d+Jr=O(L)$. Success counts dominate a binomial with $n-d$ trials and parameter $p^d$. Its mean $\mu$ is at least $\lambda L^2 e^{\lambda\delta}-o(1)$ and is $O(L^2)$. The probability of at most $d+Jr$ successes is at most $\exp(-\mu+O(L\ln L))$. Indeed for $i=O(L)$ each binomial mass is at most $e^{-\mu+i p^d}\mu^i/i!$. There are at most $(d+1)(2n)^d$ descriptions. Their log count is at most $\lambda L^2+O(L\ln L)$. The excess of the mean dominates $L\ln L$.
* **At least $J$ small sides have size greater than one.** Use two anchors on exactly $J$ such sides and one on the others. The small union has size at most $dr\le(C+1)L^2$ for large $n$. The success probability is at least $p^{s-J}(2p-p^2)^J\ge p^d(2-p)^J$. There are at least $n-d-J$ candidates. The binomial mean is at least $(\lambda(2-p)^J-o(1))L^2$. The required count is below half the mean. The binomial lower-tail bound $e^{-\mu/8}$ beats the at most $(d+1)4^d n^{d+J}$ descriptions, whose log count is at most $\lambda L^2+O(L\ln L)$. The tail bound follows by applying Markov to $2^{-X}$ and using $(1-u/2)^N\le e^{-Nu/2}$ for $X$ binomial with mean $\mu=Nu$.

Thus $\Pr(\rho\le d)=o(1)$. In particular, a single anchor per rectangle without the second case would give an insufficient estimate near the threshold.

## 4. A missing common predecessor

We give the second moment in a form usable both on the whole frame and inside a random row. Let $N$ be between two fixed positive multiples of $n$, let $k=L+O(\ln L)$ and suppose
$$
Np^k\le\lambda L^2(1-cL^{-1/3})
$$
for some fixed $c>0$. In an independent $N$-by-$N$ directed relation let $X$ count $k$-subsets of columns having no row with ones in every selected column. Then $\Pr(X=0)=o(1)$ uniformly in this range.

Put $u=p^k$ and let $I$ be the intersection size of two independent uniform $k$-sets. Independence of rows gives
$$
\mathbb E X=\binom Nk(1-u)^N,\qquad
\frac{\mathbb E X^2}{(\mathbb E X)^2}
=\sum_{j=0}^k\Pr(I=j)
\left(1+\frac{u^2(p^{-j}-1)}{(1-u)^2}\right)^N .
$$
For $j\le k-\sqrt k$ the factor is at most $\exp(Nu p^{\sqrt k}/(1-u)^2)=1+o(1)$. For the rest, with $a=\lceil k-\sqrt k\rceil$,
$$
\Pr(I\ge a)\le\binom ka(k/N)^a
\le\exp(-\lambda L^2+O(L^{3/2}+L\ln L)).
$$
Every factor is at most $\exp(Nu/(1-u)^2)$, whose exponent is at most $\lambda L^2-c\lambda L^{5/3}+o(1)$. The product tends to zero, including the diagonal. Hence the ratio tends to one and Chebyshev gives the claim.

## 5. Upper bounds in the two languages

Take $b=\lceil\tau+\delta\rceil$. Then $np^b\le\lambda L^2 e^{-\lambda\delta}$. For sufficiently large $n$ this satisfies Section 4 with, for example, $c=\lambda/3$.

**Universal modality, occurrences.** Use
$$
\left(\bigwedge_{i=1}^b E p_i\right)\longrightarrow E\bigwedge_{i=1}^b\Diamond p_i .
$$
The extension property supplies a common predecessor of any chosen witnesses on $B$. Section 4 with $N=n,k=b$ supplies singleton letters refuting the formula on $R$ with high probability. This costs $b$ occurrences.

**Basic language, distinct tests.** Write $F=\bigwedge_{i=1}^{b-1}\Diamond p_i$. Use $F\to\Diamond F$, of cost $b$ after identical tests are identified. On $B$, whenever $x$ sees witnesses for the letters, a fresh successor of $x$ can be chosen to see all the same witnesses.

For fixed $x$ reveal its row. If $x$ has no loop, its successor set $S$ excludes $x$. Conditional on this row the submatrix on $S\times S$ still has independent entries of parameter $p$. With probability $1-o(1)$ the row size differs from $pn$ by at most $n^{2/3}$, by the variance bound. For all these sizes,
$$
|S|p^{b-1}\le (1+O(n^{-1/3}))\lambda L^2 e^{-\lambda\delta}.
$$
Section 4 applies uniformly with $N=|S|, k=b-1$. It gives $b-1$ vertices in $S$ without a common predecessor in $S$. Assign them singleton letters. Now $x$ satisfies $F$ and no successor of $x$ does. To pass from a fixed unlooped root to existence with high probability, the expected number of unlooped roots failing the size or subset conditions is $o(n)$. By Markov this number is below $qn/2$ with high probability, while the independent loop bits give more than $qn/2$ unlooped roots with high probability. No independence between root tests is used.

Together with Sections 2–3 this proves the stated interval. The counting scale is related to [domination in random graphs](https://epubs.siam.org/doi/10.1137/12090054X). The calculation here uses ordered pairs, independent loops and mixed directions in the rectangle argument. It does not invoke an undirected domination theorem or claim priority.

## 6. What is checked

[RectangleCover.lean](../RandomKripke/RectangleCover.lean) proves Section 2 in `rectangle_cost_iff`. A table of $d$ operands covers all local diamonds, allowing repeats and padding. For each column side the row side is enlarged to all rows missing it. The formal separating formula places each premise inside its own implication under the outer $E$, so unused table entries impose no constraint. For an actual cover each premise holds under the witnessing valuation.

[CentreTransfer.lean](../RandomKripke/CentreTransfer.lean) verifies centre completion using two markers per diamond **occurrence**. For the fair model and $2d\le n$ it proves the failure probability for simultaneous transfer up to occurrence cost $d$ is at most
$$
n^{2d}(1-4^{-2d})^{n-2d}.
$$
It also gives one event with failure probability at most $1/n$ for all $d$ satisfying $2d+4^{2d}(2d+1)\lceil\log_2 n\rceil\le n$. This is a sufficient range, strictly weaker asymptotically than Section 1. The formalization does not certify the two-integer theorem.

Run `python experiments/rectangle_transfer_audit.py` for the small-frame checks. The script enumerates all relations through four points, compares minimum support covers with minimum families of diamond changes under completion, evaluates the separating witnesses and verifies both moments from Section 4 by exact arithmetic. The checks do not exhaust arbitrary formulas or prove the limits.
