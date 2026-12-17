# Two transition laws for modal tests on a finite random frame

*Research draft. The deterministic modal steps linked below have Lean proofs. The probabilistic estimates are hand proofs for independent review.*

## 1. Result

Fix $0<p<1$, write $q=1-p$, and sample all $n^2$ directed edges independently with probability $p$, including loops. The base $B$ is a countable frame realizing every one-point extension. We study the minimum cost of a formula valid on $B$ but refutable on the sample. The formula and the refuting valuation can depend on the sample. This direction is complementary to the relative axiomatization problem in [Goranko 2020](https://www.aiml.net/volumes/volume13/Goranko.pdf).

As in [Uniform transfer](UNIFORM_TRANSFER.md), $D_U,D_K$ count distinct local diamond subformulas with and without the universal modality, respectively. Expand local boxes first. $O_U$ counts local diamond occurrences with the universal modality. Letters and Boolean and global operations are free. Equal tests have identical syntax. An impossible separation has cost infinity.

Let $\lambda=\ln(1/p)$, $L=(\ln n)/\lambda$ and $\tau=L-(2\ln L+\ln\lambda)/\lambda$. Take any integer sequence $d=\tau+o(1)$ along a subsequence of sizes $n\to\infty$. Define
$$
u=p^d,\quad M_U=\binom{2n}{d},\quad M_K=n\binom{n-1}{d-1},
\qquad \mu_F=M_F(1-u)^n\quad(F=U,K).
$$

**Window theorem.** With high probability all three costs belong to $\{d,d+1\}$. Their lower masses satisfy
$$
\begin{aligned}
\Pr(D_U=d)&=1-e^{-\mu_U}+o(1),\\
\Pr(O_U=d)&=1-e^{-\mu_U}+o(1),\\
\Pr(D_K=d)&=1-e^{-\mu_K}+o(1).
\end{aligned}
$$
In particular $D_U=O_U$ with high probability, and
$$
\Pr(D_K>D_U)=e^{-\mu_K}-e^{-\mu_U}+o(1).
$$
The means differ by a growing factor, since $\mu_K/\mu_U\sim d/2^d$. Section 7 constructs sizes where the extra local test in the basic language is necessary with probability tending to one. This does not determine the basic-language occurrence count.

The support assertion follows from the two-integer bound of [Uniform transfer, Sections 3–5](UNIFORM_TRANSFER.md). Indeed, $\tau=d+o(1)$ and both endpoints there eventually lie in $\{d,d+1\}$. Away from that window the previous bound already fixes the three costs with high probability. Below we prove the lower masses. We use
$$
nu=(\lambda+o(1))L^2,\quad nu^2+du=o(1),\quad
\ln M_F=(\lambda+o(1))L^2,\quad \ln\mu_F=o(L^2).
$$

## 2. Two families of demands

A column demand at $a$ asks for $z\to a$, and a row demand at $h$ asks for $h\to z$. A signed set $S$ consists of $d$ distinct demands. The same vertex may occur in both roles. Its support $V(S)$ forgets the roles.

* Family $U$ contains every such set.
* Family $K$ contains one row and $d-1$ columns on distinct vertices.

These families have sizes $M_U,M_K$. Let $E_S$ be the event that no $z$ outside $V(S)$ satisfies all demands. For $h=|V(S)|$,
$$
\Pr(E_S)=(1-u)^{n-h}.
$$
The far side of every tested edge is outside the support. Thus the trials are independent, even for a vertex with both signs. The event uses no internal edges of the support. Conditional on $E_S$, the probability that some internal vertex passes is at most $d p^{d-1}$. At most two requirements collapse to a single loop at a given candidate.

Let $X_F$ count sets in family $F$ satisfying $E_S$. Call a set **usable** if $E_S$ holds and no internal vertex passes. For $K$ we also require that the row vertex $x$ reaches every selected column by one edge or by two edges through a selected column. For $d\ge 2$ the extra failure probability is at most
$$
(d-1)(1-p^2)^{d-2}.
$$
For each destination, the $d-2$ other columns give independent two-edge trials inside the support. All these estimates are uniform in $S$. Thus $\mathbb E X_F=(1+o(1))\mu_F$ and the expected number of unusable sets counted by $X_F$ is $o(\mu_F)$.

## 3. Usable sets give separators

Write $E=\neg U\neg$ for the global existential modality. For a signed set with columns $C$ and rows $H$, use distinct letters $P_a,Q_h$ and the formula
$$
\left(\bigwedge_{a\in C} E P_a\ \land\
\bigwedge_{h\in H} E\neg\Diamond Q_h\right)
\longrightarrow
E\left(\bigwedge_{a\in C}\Diamond P_a\ \land\
\bigwedge_{h\in H}\neg Q_h\right).
$$
The extension property supplies a point joined both ways to witnesses of the premise. On the sample put $P_a=\{a\}$ and $Q_h=\{y:\neg R(h,y)\}$. The premise holds, while the conclusion needs a point satisfying all demands. This uses $d$ occurrences. The [signed formula proofs](../RandomKripke/SignedTests.lean) check cost, base validity and refutation.

For a usable $K$ set, write $x$ for the row vertex. Mark all columns seen by $x$ as first-level vertices. For each remaining column choose a first-level parent that sees it. For a child put $A_j=P_j$. For a first-level vertex put
$$
A_i=P_i\land\bigwedge_{j\text{ child of }i}\Diamond P_j.
$$
Use the basic formula
$$
\left(\bigwedge_{i\text{ first-level}}\Diamond A_i\right)
\longrightarrow
\Diamond\left(\bigwedge_{i\in C}\Diamond A_i\right).
$$
All $A_i$ have witnesses if the premise holds. Extension supplies a successor of the evaluation point seeing those witnesses. Singleton letters make the premise true at $x$ in the sample, and the conclusion would yield a passing candidate. The inner tests for children repeat exactly the tests in the conclusion. There are at most $d$ distinct tests. The [routing proofs](../RandomKripke/RootedTests.lean) verify the syntax table and both semantic claims.

## 4. Reduction to singleton sides

An empty rectangle has nonempty column side $A$ and row side $H$ and no edges from $H$ to $A$. Its support is $A\cup H$. The [finite characterization](../RandomKripke/RectangleCover.lean) implies every separator using at most $d$ distinct tests gives a cover by at most $d$ such rectangles. For a fixed refutation, take each operand's truth set for $A$ and all rows missing $A$ for $H$. Discard empty sides. If a point were uncovered, completing its row and column would preserve all subformula values, contradicting base validity.

**Claim.** With high probability every cover by at most $d$ rectangles has exactly $d$ rectangles, each with a singleton side. Choosing a singleton side in each produces distinct signed demands satisfying $E_S$.

Here are the estimates at the critical scale. Take $r=\lceil CL\rceil$ with $C>2\lambda/\ln(1/q)$. With probability $1-o(1)$ no empty rectangle has both sides of size at least $r$, by $n^{2r}q^{r^2}=o(1)$. On the remaining event designate a smaller side in each rectangle. Anchor it at one of its points. An anchor on the column side requires an edge to it, and an anchor on the row side requires an edge from it. For a larger designated side we may take two distinct anchors and require either corresponding edge. Passing all requirements excludes the candidate from every opposite side. Hence every passing candidate must belong to the union of designated sides.

Fix an integer $J$ so large that $\lambda(2-p)^J>\max(2(C+1),8(\lambda+1))$. If at least $J$ designated sides are nonsingletons, double exactly $J$ of them. If there are between one and $J-1$, double just one. Denote the number doubled by $j$. Outside the anchors there are at least $n-d-j$ independent trials. Each has success probability at least $p^d(2-p)^j$ by positive association of increasing events, including repetitions across rectangles. The short induction proving this inequality is in [Uniform transfer, Section 3](UNIFORM_TRANSFER.md). [AnchorProbability.lean](../RandomKripke/AnchorProbability.lean) proves the bound in `anchor_lower_bound` for all rational biases by weighting the Boolean cube. This calculation allows arbitrary overlaps between demands but uses two distinct bits in each doubled demand. For any fixed finite pattern the real-bias inequality also follows by continuity. There are at most $(d+1)4^d n^{d+j}$ descriptions, with log count $(\lambda+o(1))L^2$. No conditioning on the empty rectangles is used.

* For at least $J$ nonsingletons the small union is at most $dr\le(C+1)L^2$. The binomial lower tail at half the mean is bounded by $\exp(-(\lambda(2-p)^J/8+o(1))L^2)$.
* For one to $J-1$ nonsingletons the small union is at most $d+Jr=O(L)$. At most this many successes has probability at most $\exp(-(\lambda(2-p)+o(1))L^2)$ by summing the first $O(L)$ binomial masses. The extra factor $2-p>1$ is essential here.

Both union bounds tend to zero. With only singleton sides, delete repeated signed demands. If $s<d$ remain, no outside point passes, of probability $(1-p^s)^{n-|V(S)|}$. Summing over at most $d(2n)^d$ descriptions costs at most
$$
d(2n)^d\exp(-(n-d)p^{d-1})=o(1)
$$
because $1/p>1$. This proves the claim and gives the necessary $U$ event $X_U>0$.

## 5. Why the basic language has a smaller family

A row anchor is **unpaired** if its vertex carries no column demand. The key observation is that an unpaired row in a basic refutation must coincide with the root of that refutation, with high probability simultaneously for all covers.

For $i\in S$ let $W_i$ consist of outside points passing all demands except $i$ and failing $i$. With high probability, simultaneously for all $S$ satisfying $E_S$,

1. every $W_i$ is nonempty,
2. if $i$ is a row at $h_i$, each $x\ne h_i$ sees some point of $W_i$.

Indeed a candidate has probability $u$ of passing everything and $q p^{d-1}$ of belonging to $W_i$. For a different row anchor $x$, every point of $W_i$ is already seen by $x$. For any other $x$ the edge $x\to z$ for an outside candidate $z$ is an unused coordinate, even when $x=z$ or $x$ is a column only. These bits are independent across outside candidates and of all outside tests. Therefore the probability of $E_S$ and failure of either condition at specified indices is bounded by
$$
(1-u-qu)^{n-d}.
$$
A union bound over at most $M_U d(n+1)$ choices works because $q>0$ is fixed.

Now fix a basic formula refuted at $x$. Section 4 leaves one active rectangle per distinct test. If $i$ is a column, $A_i=\{a_i\}$. If $i$ is a row, the rows missing $A_i$ are exactly $\{h_i\}$. For every row $i$, $W_i\subseteq A_i$. Indeed these vertices are outside the anchors and excluded from all the other supports, so the cover forces this inclusion.

Suppose row $j$ is unpaired and $h_j\ne x$. Delete $h_j$. At each remaining point all original successful diamond tests retain a witness. Column witnesses survive by the unpaired condition. For row $i$, a point where that test was true differs from $h_i$ and thus sees a point of $W_i$. Induction preserves all subformulas on the remaining domain because there is no global modality. Pick $c\in W_j$ and complete its row and column in the reduced frame. At $c$ every test already succeeds. For any test whose operand contains $c$, the only possible missing row was $h_j$, since $c$ was outside the other supports. Completing at $c$ again preserves every truth value. The resulting frame has a centre yet refutes a base validity, a contradiction.

[StarDeletion.lean](../RandomKripke/StarDeletion.lean) proves this implication as `unpaired_row_is_root`. It keeps the deleted point in the domain but cuts all edges into it except the edge from the new centre. All tests there already have retained witnesses. This has the same effect at the root.

There can be at most one unpaired row. For the lower bound on basic cost, suppose $\mu_K=O(1)$. Sets with no rows have count $\binom nd=M_K/d$. With $s\ge1$ rows, at most one unpaired, the count is at most
$$
\binom n{d-s}\, n\,\binom{d-s}{s-1}.
$$
Choose columns, then one distinguished row (the unpaired one if present), then all remaining rows from the columns. For $s\ge2$ the ratio to $M_K$ is at most
$$
\frac n{n-d+1}\left(\frac{d^2}{n-d+1}\right)^{s-1}.
$$
Their sum is $o(1)$. With one paired row the count is $(d-1)\binom n{d-1}=o(M_K)$. Every such exceptional set has event probability $(1+o(1))(1-u)^n$. Thus with high probability a basic separator of cost at most $d$ requires $X_K>0$ whenever $\mu_K$ is bounded. For diverging $\mu_K$ only the upper construction is needed.

## 6. Counting the rare events

The same argument works for both families. Write $M,\mu,X$ for the chosen family. If $\mu\to0$ the first moment suffices. For $\mu\to a\in(0,\infty)$ we prove $X$ converges to a Poisson variable of mean $a$. For $\mu\to\infty$ the second moment gives $X/\mu\to1$ in probability.

Fix a factorial moment order $b$. In an ordered tuple of $b$ distinct sets, join two sets if $d-|S_i\cap S_j|<m=\lceil\sqrt d\rceil$, using intersection of signed demands. At a candidate outside the combined support the two pass events have intersection probability $u p^{d-|S_i\cap S_j|}$. Different outside candidates use disjoint edges.

**No close pairs.** At each outside candidate the union of pass events has probability between $bu-\binom b2 u p^m$ and $bu$. Since $nu p^m+nu^2+du=o(1)$, the probability that none passes anywhere outside the combined support is $(1+o(1))(1-u)^{bn}$. The remaining checks involve only edges internal to the combined support, independently of the preceding event. Their failure probability is at most $b^2d p^{d-1}=o(1)$. The estimates are uniform. Each set has at most
$$
H=\sum_{j<m}\binom dj\binom{2n}j=\exp(o(L^2))
$$
close choices, including itself. Thus $(1-o(1))M^b$ tuples have no close pairs.

**At least one close pair.** Let $c$ be the number of connected components of this auxiliary graph, and $t\ge1$ the number with more than one member. The number of tuples is at most $O_b(1)M^c H^{b-c}$ by traversing a spanning forest. Each nonsingleton component contains two distinct sets whose union of pass events has probability at least $(2-p)u$. Across components all pair intersections are at most $u p^m$. A candidate therefore passes some set with probability at least $(c+qt)u-O_b(u p^m)$. Ignoring internal checks gives a joint upper bound
$$
\exp(-(c+qt)nu+o(1)).
$$
After multiplying by the tuple count, this is at most $\exp(-qt\lambda L^2+o(L^2))=o(1)$ for each component pattern. This estimate permits shared anchors, opposite signs and arbitrarily close clusters of distinct sets.

It follows that $\mathbb E (X)_b=(1+o(1))\mu^b+o(1)$ for each fixed $b$, where the subscript denotes a falling factorial. For bounded positive limiting mean these are the Poisson factorial moments. Equivalently, for the probability of zero, inclusion-exclusion truncated at successive even and odd orders gives the exponential series bounds, then one lets the order tend to infinity. For diverging mean take $b=2$ and use Chebyshev. The unusable count from Section 2 is negligible by Markov, absolutely for bounded mean and relative to $\mu$ for diverging mean.

Combining the necessary and sufficient events proves the three lower masses by subsequences. Since $D_U\le O_U$ and $D_U\le D_K$ deterministically, the equality and strict-gap probabilities follow without any assumption of independence between the two counts.

## 7. Realizing the windows

For each large integer $d$ let $a_d$ be the larger positive solution of
$$
a_d p^d=d\ln(2a_d)-\ln(d!).
$$
The left side minus the right side is strictly increasing above $d p^{-d}$. Substitution of $a=c d^2 p^{-d}$ gives sign determined by $c-\lambda$ for fixed $c\ne\lambda$, using $\ln(d!)=O(d\ln d)$. Hence $a_d\sim\lambda d^2 p^{-d}$. Set $r_d=d\ln2-\ln d$.

Take $n$ to be the nearest integer to $a_d+y p^{-d}$, with $|y|=O(d)$. Then $d=\tau(n)+o(1)$ and
$$
\ln\mu_U=-y+d\ln(1+y/(a_dp^d))+o(1),\qquad
\ln\mu_K=\ln\mu_U-r_d+o(1).
$$
Indeed the falling-factor corrections are $O(d^2/n)$ and the log-probability correction is $O(np^{2d})$. Rounding changes the logs by $o(1)$.

* At $y=x$ fixed, $\mu_U\to e^{-x}$ and $\mu_K\to0$.
* At $y=-r_d+x$ fixed relative to the second window, $\mu_K\to\exp(-x-\ln 2/\lambda)$ while $\mu_U\to\infty$. The constant shift comes from the logarithm in the display.
* At $y=-r_d/2$, $\mu_U\to\infty$ and $\mu_K\to0$. Thus with high probability $D_U=O_U=d$ and $D_K=d+1$ on these sizes.

The transition laws are asymptotic. Small frames can have non-singleton covers and exceptional witnesses. The [finite audit](../experiments/transfer_window_audit.py) checks the identities and constructions used by the argument, without treating small-sample frequencies as estimates of the limits. No bibliographic priority is claimed.

## 8. An explicit finite bound

Take $p=1/2$, $d=256$ and $n=47105\cdot 2^{256}$. Then
$$
\Pr(D_U=O_U=256,\ D_K=257)>1-2^{-55}.
$$
The large size is chosen for an explicit error bound. This is a finite application of the estimates, independent of the $o(1)$ terms and the preceding two-integer theorem. The [rational certificate](../experiments/transfer_gap_certificate.py) verifies the arithmetic of the following argument. It does not enumerate a frame of this size.

**Lower costs excluded.** Put $r=560$, $J=8$, $u=2^{-d}$. The following six bounds exclude $D_U<d$ and $D_K\le d$ outside their union.

1. Both sides large, bounded by $n^{2r}2^{-r^2}$.
2. One to $J-1$ nonsingleton designated sides. Set $j=1$ and $a=d+(J-1)r$.
3. At least $J$ nonsingleton designated sides. Set $j=J$ and $a=dr$.

For each of items 2 and 3 the bound is
$$
(d+1)4^d n^{d+j}16^a
\exp\left(-\frac{15}{16}(n-d-j)u(3/2)^j\right).
$$
This is Section 4 with Markov applied to $16^{-X}$ for the number $X$ of successes. In particular $X\le a$ implies $16^{-X}\ge16^{-a}$.

4. Fewer than $d$ distinct demands, bounded by $d(2n)^d\exp(-2(n-d)u)$.
5. Private supply failure, bounded by $M_U d(n+1)\exp(-3(n-d)u/2)$.
6. At most one unpaired row, bounded by
$$
\left(\binom nd+2n\binom n{d-1}\right)\exp(-(n-d)u).
$$
Indeed the row count in Section 5 divided by $n\binom n{d-1}$ is at most $(d^2/(n-d+1))^{s-1}$ for $s\ge1$. This ratio has geometric sum at most two. Items 1–4 alone force every cover of size at most $d$ to have exactly $d$ distinct demands. Items 5–6 then preclude a basic separator of that cost by the root argument.

**Upper costs attained.** Apply Section 2 separately at $k=d$ for $U$ and $k=d+1$ for $K$. In each case let $M$ be its family size at $k$, $v=2^{-k}$, $c=nv$, and $X$ the number of sets with no outside candidate. Put
$$
s=80,\quad H=\sum_{j=1}^{s-1}\binom kj\binom{2n-k}j,\quad
e=4kv+2cv/(1-v),\qquad t=c2^{-s}+e.
$$
For signed distance $j=k-|S\cap T|$ (including the diagonal at $j=0$), ignoring the internal checks gives
$$
\frac{\Pr(E_S\cap E_T)}{(1-v)^{2n}}
\le\frac{(1-2v+v2^{-j})^{n-2k}}{(1-v)^{2n}}
\le\exp(c2^{-j}+e).
$$
The last inequality uses $-v/(1-v)\le\ln(1-v)\le-v$. Each set has at most $H$ distinct neighbours at distance below $s$, and $\mathbb E X\ge M(1-v)^n$. Thus
$$
\frac{\operatorname{Var}X}{(\mathbb E X)^2}
\le M^{-1}\exp(c+e)+H M^{-1}\exp(c/2+e)+2t.
$$
Here $0<t<1/2$ and $\exp(t)-1\le 2t$. By Chebyshev, the probability of $X$ at most half its mean is at most four times this sum. The probability of at least half the mean being unusable is at most twice
$$
2kv+\mathbf1_{\{K\}}(k-1)(3/4)^{k-2}
$$
by conditional expectation and Markov. These two estimates suffice for existence of a usable set, hence for the upper bounds by Section 3.

**Arithmetic.** The script encloses $\ln 2=2\sum_{i\ge0}3^{-(2i+1)}/(2i+1)$ by 14 terms and a geometric tail. It rounds each exponential bound upward to a power of two using exact rational arithmetic and the bit lengths of the positive integer factors. The largest individual upper bounds are $2^{-60}$ and $2^{-61}$ from the two far-pair terms. Summing all fourteen rounded terms gives less than $2^{-55}$.
