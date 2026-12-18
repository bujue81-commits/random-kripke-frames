# The two-letter local rule problem

**Research draft.** The reduction of the full finite model property to local rules is [verified in Lean](DEPTH_THREE_REDUCTION.md). The following two-letter application depends on hand proofs, including the earlier [sieve](TWO_TEST_TABLES.md), [completion](TWO_TEST_COMPLETION.md), [multiplicity estimates](COLOUR_CAPACITY.md) and [two general criteria](ROW_CONSTRUCTIONS.md). It needs independent review. The [finite audit](../experiments/local_rules.py) classifies truth tables and checks the two boundary lists. It does not prove the asymptotic estimates.

## 1. Claim and finite certificate

Let $G_n$ have independent fair directed edges with loops. Let $g$ be **any Boolean combination** of $p,q,\Diamond p,\Diamond q$. For each fixed $g$ we obtain the following dichotomy.

* The probability that some valuation makes $g$ true everywhere tends to zero.
* Some fixed nonempty finite frame $D$ admits such a valuation and satisfies $\limsup_n\Pr(G_n\twoheadrightarrow D)>0$ for surjective bounded morphisms.

The conclusions are mutually exclusive by pulling valuations back. The second supplies a counterframe validating the entire almost sure logic for $\neg\Box\Box g$ as well as $\neg U g$. In the first case both formulas are almost surely valid, since with high probability every vertex can reach every vertex in exactly two steps. No limit for the second probability is asserted.

With $P,Q$ the two truth sets, use $X=P\setminus Q$, $Y=Q\setminus P$, $Z=P\cap Q$, $O$ their exterior. Record each row as membership and hit masks $m,h$ with bits 1 for $P$ and 2 for $Q$. A code like `3/02/1/1` gives the lists of hits for $O,X,Y,Z$ respectively, with a dash for an empty list. A **rule** permits any subset of the listed rows. An **exact support** requires every listed row as well. A free support can also satisfy arbitrarily many fixed copies of its rows on a positive image.

There are $2^{16}$ Boolean functions including the constantly false rule. An allowed family is positive if any exact subset has a positive image at unit demands. It is negligible if every exact subset is negligible, by a finite union bound. No nonempty frame has empty support.

| Stage | Positive rules | Negligible rules | Undecided |
|---|---:|---:|---:|
| Through [the two general criteria](ROW_CONSTRUCTIONS.md), including their unit cases | 63,863 | 1,636 | 37 |
| After Sections 2–5 | 63,892 | 1,644 | 0 |

The [boundary file](../experiments/results/two_bit_rules.txt) gives **46 minimal positive rules** and **29 maximal negligible rules**. For every allowed family the audit checks containment in both directions independently of the subset recursion. For each minimal positive family the exact support has a positive certificate. Every exact subset of each maximal exclusion has a zero certificate. For example `3/02/1/1` is minimal positive. Deleting its single row $(1,2)$ leaves `3/0/1/1`, contained in the maximal exclusion `3/0/01/1`.

### Stronger demands that remain open

Among the 478 ordered exact supports left for arbitrary demands at the previous checkpoint, the dense construction gives 182 free cases, growing marks give 9 and the overlapping sets give 2. The two exclusions give 2 and 4 zero cases. These counts use the priority in `pair_method` after the previous free tests.

| Nonempty exact supports | Ordered count |
|---|---:|
| Zero | 36,593 |
| Free | 28,651 |
| One row limited to one copy | 12 |
| Arbitrary demands unresolved | 279 |

This leaves [148 cases up to exchange](../experiments/results/two_test_after_rules.txt). For a rule, a single positive subset suffices even when the larger exact support is unresolved. The result does not decide all two-test formulas with extra letters, which can require distinct copies or simultaneous occurrence of several rows.

All positive constructions below use the [completion and second moment argument](ROW_CONSTRUCTIONS.md#1-completion-and-the-order-of-conditioning). We count candidates before selecting a witness. Constants in bounds may depend on any fixed demands. A mark is a singleton class.

## 2. Two exclusions

Put $L=\log_2 n$. With high probability every independent set has size at most $3L$ by the first moment $\binom n j2^{-j^2}$ at $j=\lceil3L\rceil$. Independence here includes absence of loops. Harmless integer roundings in the cutoffs are implicit.

### Two independent squares

Consider the allowed family `3/02/01/0`. Both $P,Q$ are independent and every point outside their union hits both. Write $p=|P|$, $q=|Q|$, $z=|P\cap Q|$, $x=p-z$, $y=q-z$. Restrict to $p,q\le3L$ by the preceding bound. The expectation for these sizes is
$$
 \binom np\binom pz\binom{n-p}{q-z}\,
 2^{-p^2-q^2+z^2}
 (1-2^{-p}-2^{-q}+2^{-p-q+z})^{n-p-q+z}.
$$
Terms with $\min(p,q)<L-4\log_2 L$ are negligible even after summation. The exterior factor is at most $\exp(-\Omega(L^4))$ against $\exp(O(L^2))$ choices.

For $z\le L-12\log_2 L$ the remaining exterior probability is at most $(1+o(1))\exp(-n2^{-p}-n2^{-q})$ uniformly. Relative to independent choices of two sets the overlap factor, including savings in the squares, is at most
$$
 (pq/n)^z 2^{z^2}\le (9L^{-10})^z .
$$
It remains to square a sum of terms at most $e^{-\lambda}\lambda^p/p!$ with $\lambda=n2^{-p}$. For $p$ in this range only boundedly many $p$ satisfy $p/2\le\lambda\le2p$, each contributing $O(L^{-1/2})$ by Stirling. The others are exponentially small in $L$ by the Poisson tail bound. This also covers disjoint sets.

For $z>L-12\log_2 L$, put $d=2^{-x}+2^{-y}-2^{-x-y}\ge2^{-\min(x,y)}$ and $\lambda=n2^{-z}$. Bounding the choice of $Z$ first, the expectation is at most
$$
 (1+o(1))\frac{\lambda^z e^{-\lambda d}}{z!}
 \frac{(n2^{-2z})^{x+y}}{x!y!}
 \le (1+o(1)) 2^{(L-3z/2)(x+y)} .
$$
Here the exponential approximation loses only $o(1)$ in the exponent, and the Poisson mass is bounded by one after extracting $d^{-z}$. Sum geometrically for $x+y\ge1$. For $x=y=0$ use the preceding single Poisson sum in $z$. This excludes every subset of this allowed family.

### One silent side

Consider `3/0/01/1` with both $X,Y$ nonempty, as required by the new exact-support test. Write $k=|Q|$, $x=|X|$, $s=k+x$. Both $Q$ and $X$ are independent, and the rows missing $Q$ are exactly $Q\cup X$. Every $X$ row misses $X$. Among $Q$ let $b$ rows miss $X$. All these must be in $Y$, since $Z$ must hit $X$. For the exterior test enlarge $P$ to $P^*=X\cup\{u\in Q:u\text{ hits }X\}$. This avoids counting multiple choices of which points of $Q$ to put in $Z$.

Write $B(N,p;j)$ for a binomial point probability. The expected number of such pairs $Q,X$ passing the necessary exterior test, at fixed $k,x,b$, is
$$
 B(n,2^{-k};s)
 \binom{x+b}b B(s,2^{-x};x+b)
 \left(1-\frac{2^{-s}(2^b-1)}{1-2^{-k}}\right)^{n-s}.
$$
Indeed, first select the $s$ rows missing $Q$ and designate $x$ of these as $X$. Among the $s$ rows, $X$ and exactly $b$ others miss $X$. Exterior rows already hit $Q$. To miss $P^*$ they must miss $X$, and hit $Q$ only in the $b$ exceptional positions.

Restrict to $k,x\le3L$. The middle product is at most $2^s$. We may assume $|k-L|\le5\log_2 L$, since the first mass otherwise has a lower tail at mean at least $L^5$, or an upper tail at mean at most $L^{-5}$ and $s\ge L$. The middle product is also at most $\binom sx2^{-x^2}$ by its original choice description. Thus $x>5\log_2 L$ gives a negligible sum. For the remaining terms $b>15\log_2 L$ is negligible by the exterior exponential, using $n2^{-s}\ge L^{-10}$.

Now $s=L+O(\log L)$, $x+b=O(\log L)$. Unless $\lambda=n2^{-k}$ lies in $[s/2,2s]$, the first mass dominates the polynomial middle factor exponentially. In this interval put $u=2^{-x}$ and $h=x+b$. For large $n$, $(n-s)2^{-s}\ge su/3$ and $s-h\ge 0.9s$. For $b\ge1$ the product of the last two factors is bounded by
$$
 \binom hb\frac{(su)^h}{h!}\exp[-su(0.9+(2^b-1)/3)]
 \le \binom hb(0.9+(2^b-1)/3)^{-h}=O(1).
$$
For $b=1,2$ the exponential beats a polynomial in $h$, and for $b\ge3$ the base exceeds two. For $b=0$ the bound one is immediate. Each first mass is $O(L^{-1/2})$, with only $O(1)$ central choices of $k$ for each $x$. Summation gives $O((\log L)^2/\sqrt L)=o(1)$. The finite sieve handles exact subsets having an empty side separately.

## 3. A dense second set

Suppose the exact support satisfies all the following, possibly after exchanging tests.

* Both $X,Y$ are present. The $O$ hits are 3 or 03.
* On $P=X\cup Z$ only hits 0 and 2 occur, including at least one row with hit 2.
* $Y$ includes hit 3. At least one row outside $P$ has hit 0 or 2.

Then the support is free. We let most $Y$ points come from large exterior classes. This makes the test $Q$ easy to hit, with a prescribed finite set of exceptions.

Take $n=k2^k$. Choose an independent $P$ of size $k$. Reserve a fixed list of marks in $P$ for all demanded $X,Z$ copies, named by order. Give the remaining $S$ any one present row on $P$ of hit 2. Require exactly $t\ge1$ rows outside $P$ missing $P$. These form $F$, a fixed list of all demanded copies of $O_0,Y_0,Y_2$ that occur, named in order. This initial count concentrates by [the small exterior layer estimate](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions). Its mean is asymptotic to $k^t/(t!\sqrt{2\pi k})$.

For each nonempty subset $J$ of the $P$ marks, count exterior rows hitting $P$ exactly in $J$. Condition on all these counts lying between $k+\sqrt k$ and $k+2\sqrt k$, at probability bounded below as in [Criterion II](ROW_CONSTRUCTIONS.md#3-two-growing-scales). Reserve the required $Y_1$ marks $W$ in the cell $J$ consisting of all $X$ marks, which is nonempty. Choose them by order. The remaining rows in these cells form groups $R_J$. All remaining exterior rows hit $S$.

The marks now comprise those of $P$, $F$, and $W$. Require the arrows between marks to be present exactly when the target membership is contained in the source hit. These prescriptions agree with all previously exposed entries, and cost a fixed positive factor. Indeed $P$ and $F$ miss $P$, while $W$ hits exactly the $X$ marks there. All marks miss $S$. Split $S$ by its outgoing bits towards $F,W$ into pieces of linear size in $k$ with high probability.

For **every** remaining exterior point expose its incoming bits from the marks. If no mark with hit 0 or 1 sends an arrow to it, toss an independent fair coin to choose between $Y_3$ and $O_3$. Otherwise label it $O_3$. Include the incoming vector and label in each partition signature. Every permitted vector and label has probability bounded below by a positive constant. This makes the arrows from each mark constant on every class. Marks with hit 0 or 1 see no $Y$ in these classes, while every mark with hit 2 has classes of $Y_3$ it hits. No new point has membership in $P$.

Split each $R_J$ by these incoming data and by its bits towards $F,W$. The resulting pieces have linear size in $k$ with high probability. Their rows already hit $P$ and will hit $Y$ by the fresh edges from unmarked points. For exterior rows hitting $S$, classify by the same data and all hits on the active classes. The extra incoming data are independent of those outgoing signatures. A whole missed $R_J$ is already above threshold. A partial nonempty selection has binomial fluctuations of variance of order $k$, conditional on the count and all other groups. With none missed the hit on $S$ saves a linear part of $k$. Thus the abundance argument of [Section 1 of the construction note](ROW_CONSTRUCTIONS.md#1-completion-and-the-order-of-conditioning) applies. In particular classes hitting every active piece occur for all permitted incoming data and labels. Split them further to supply demands.

Only arrows **from marks** to the final classes and to $R$ were exposed as incoming data. All unmarked active rows hit every $R$ piece with high probability. Every unmarked row hits every final class by fresh bits. Thus $S$ sees exactly 2, all unmarked exterior points see 3 and the prescribed marks see their required hits. This proves the claim even when the ordinary pool is in $Z$ and only finitely many $X$ points are used.

## 4. Two equal growing groups of marks

Suppose $O$ has only hit 3, $Z$ has exactly hits 1 and 2, and both $X,Y$ are nonempty. **Any nonempty hit lists for $X,Y$ are allowed.** The support is free.

### Choice of parameters

Let $r\to\infty$, $a=2(2^r-1)$, $b=a+1$, $k=2rb$ and $n=2r\,2^k$. In a $k$-set $C$ choose disjoint ordered groups $X,Y$ of $r$ marks each, unordered within each group. The remaining $S$ has membership 3. Subdivide each of $X,Y$ deterministically by vertex order into the required hit labels and sufficiently many pieces for their demands. Each piece has size at least $c r$ for a fixed $c>0$. Prescribe the edges from each marked row within $C$ exactly, avoiding $S$ and hitting **all** points in each of the groups indicated by its hit mask, no others.

Every $S$ row must see a nonempty subset of exactly one of $X,Y$ and nothing else in $C$. These are $a$ words. Each exterior row must hit both tests, excluding $b$ words, namely those same words and the empty one. The mean candidate count is
$$
 \mu=\binom nk\frac{(k)_{2r}}{(r!)^2} 2^{-k^2}a^{k-2r}(1-b2^{-k})^{n-k}
 \sim\frac{(k/a)^{2r}}{(r!)^2\sqrt{2\pi k}}(a/b)^k
 \sim\frac{4^r}{2\pi r\sqrt{2\pi k}}\to\infty .
$$
Here $r^2/k\to0$, $k/b=2r$ and $k/b^2\to0$. The freedom to partition the marks matters even when both groups have all-zero outgoing rows.

### Overlap estimate

Use the padded words and notation of [Criterion I](ROW_CONSTRUCTIONS.md#2-a-fixed-number-of-marks). Disjoint candidates are independent. The small-overlap geometric estimate still holds. For $j=k-t>k/2$ and $t\ge\lceil 4\log_2 k\rceil$, the same coarse bound $I^{-1}(kn2^{-3k/2})^t\exp(k+o(1))$ has vanishing sum, since $\ln I=(1-\ln b)k+O(\ln k)$.

For $0\le t<\lceil 4\log_2 k\rceil$ we have $j-4r$ or more common ordinary rows. Use the bound $N_A\le a2^t$ and $\gamma=N_B/(b2^t)$. Uniformly, the logarithm of the normalized contribution at a given overlap, using the worst choice of marks under consideration, is at most
$$
 k\big(\ln(b/a)+\gamma-1\big)+O((\ln k)^2).
$$
Indeed the prefactor contributes $(-1+\ln b-t\ln2)k+O((\ln k)^2)$, and common ordinary rows contribute at most $(t\ln2-\ln a)k+O((\ln k)^2)$. This bound is useful even if the last upper bound is positive.

Except for identical groups up to exchange on the same core, $\gamma$ is bounded away from one.

* If $t>0$, take any exclusive coordinate on the second side. For ordinary padding at most half the extensions are allowed. For a mark, every forbidden word on the second side selecting any point of the opposite group ceases to be forbidden when this bit is flipped. There are $2^r-1$ such words. The fibre calculation below gives a uniform gap.
* For $t=0$ and differing mark unions, an ordinary position on the other side rules out at least $2^{r-1}$ words using that mark. For the same union and genuinely different splits, the intersection has size $2(2^h+2^{r-h})-3$ with $1\le h<r$, at most $3b/4$.

For the first case explicitly write $u_i,v_i$ for the two fibre sizes at projection $i$, $M=2^t$. Then
$$
 1-\gamma\ \ge\ \frac{\sum_i v_i(M-v_i)}{2bM}
$$
by $2u_iv_i\le u_i^2+v_i^2$. For any exclusive mark, in each fibre let $w_i$ count the words selecting an opposite mark. Flipping injects these into the missing extensions, so $M-v_i\ge w_i$. If $v_i\ge M/2$ then $v_i(M-v_i)\ge Mw_i/2$, and if $v_i<M/2$ the same follows from $v_i\ge w_i$. Therefore $1-\gamma\ge(2^r-1)/(4b)$. The padding case follows directly from $v_i\le M/2$.

This gap dominates $\ln(b/a)=o(1)$. The two possible identical or exchanged candidates per first candidate contribute at most $2/\mu$. The count concentrates.

### Bounded image

For $S$ split by hits on the fixed number of pieces in $X,Y$. Each allowed signature has expected size at least a constant times $k2^{cr}/a$. The exterior rows missing $S$ form $R$ and hit both $X,Y$. Split them by the same signatures. Each allowed piece has mean at least a constant times $n2^{-k}2^{2cr}$. In particular all these pieces, and the $S$ pieces, exceed $k^\delta$ with high probability for some $\delta>0$. The total size of $R$ is polynomial in $k$ with high probability. For example its mean is at most $2n2^{-k+2r}=O(k^2)$.

For rows hitting $S$, a missed sum involving $R$ has binomial fluctuations from the selected rare cells, with variance at least of order $k^\delta$ before revealing their counts and conditional on the split of $S$. With none missed the hit on $S$ suffices for separation. All columns into $R$ and the bulk are fresh. Apply the completion argument. Splitting into finitely many additional labels for the $Z$ demands does not change the estimates.

## 5. Overlapping sets with one exceptional direction

The support `3/02/1/1` is free. Thus the rows required are $O_3,X_0,X_2,Y_1,Z_1$. Points in $X_0$ will account for all exterior misses of the independent set $Q$. There are exponentially many ways to split $Q$ into $Y,Z$. This will pay for simultaneous absences from the $X_0$ marks.

### First count and conditional choices

Fix $t\ge1$ copies of $X_0$, taking at least the demand. Choose a fixed integer $c\ge t+2$, put $\alpha=2^{-c}$ and take $k\to\infty$ through multiples of $2^c$. Set $n=k2^k$, $d=\alpha k$ and $z=k+c-t-d$. Count independent $k$-sets $Q$ with exactly $t$ outside rows missing $Q$, called $F$, and with $F\times F$ empty of arrows. As in Section 3 the mean is asymptotic to $2^{-t^2} k^t/(t!\sqrt{2\pi k})$, and the count concentrates.

Condition on a specified such candidate and on $F$. Let $N=n-k-t$. Each of the other $N$ rows is independent conditional on hitting $Q$. Choose $D$ of size $d$ among them and $Z\subset Q$ of size $z$. Put
$$
 X=F\cup D,\quad Y=Q\setminus Z,\quad P=X\cup Z,\quad |P|=k+c.
$$
Require $F$ to miss $D$, all $D$ rows to miss $P$, and the other $N-d$ rows to hit $P$. The $D$ rows must therefore hit $Y$. For one row conditional on hitting $Q$ the chance to miss $P$ is
$$
 \rho=2^{-(k+c)}(1-2^{-(k-z)})/(1-2^{-k}).
$$
The conditional mean count of second choices is
$$
 \binom Nd\binom kz 2^{-td}\rho^d(1-\rho)^{N-d}
 =\exp\!\left(k[H(\alpha)-t\alpha\ln2]+o(k)\right),
$$
where $H(u)=-u\ln u-(1-u)\ln(1-u)$. This follows from $N\rho=d+o(1)$ and Stirling. The rate is strictly positive since $H(\alpha)>\alpha c\ln2$.

### Conditional second moment

Let $i,j$ be the overlaps of $D,D'$ and $Z,Z'$ respectively. Write $p_i,q_j$ for their independent hypergeometric masses and $e=d-i$, $f=z-j$. The normalized joint contribution is bounded by
$$
 p_i q_j\,2^{i(2t+i+j)}
 \exp\left(d2^{-e-f}+o(1)\right).
$$
Indeed the shared zero requirements from $F$ save $ti$ bits. Each common $D$ row saves $t+i+j$ bits because this is the size of $P\cap P'$. Conditioning on hitting $Q$ contributes at most $1+o(1)$ in total since $k-z=\alpha k+O(1)$. Drop hit tests inside $D\cup D'$. Outside it the double miss conditional on hitting $Q$ is at most $2^{-(k+c)-e-f}/(1-2^{-k})$. Dividing by the single hit probabilities yields the stated uniform bound. The error in dropping at most $2d$ hit tests is $O(d\rho)=o(1)$.

For $i=0$ the sum is at most $1+o(1)$. For $1\le i\le d/2$ use $p_i\le(d^2/N)^i$ and $j\le z$, giving a vanishing geometric sum since $2t+i+z\le k+c+t-d/2$. For $i>d/2$ write $2t+i+j=k+c+t-e-f$. The estimate
$$
 p_i\le\binom di(d/N)^i\le 2^d(d/N)^i
$$
shows that for $e+f$ at least a sufficiently large fixed constant the sum is exponentially small. Indeed the logarithm is bounded by $O(k)-i(e+f)\ln2$ uniformly.

For each bounded $e+f$ use
$$
 p_i=\binom de\binom{N-d}e/\binom Nd,\qquad
 q_j=\binom zf\binom{k-z}f/\binom kz .
$$
The logarithmic rate per $k$ of the bound is
$$
 -H(\alpha)+t\alpha\ln2
 -\alpha(e+f)\ln2-\alpha(1-2^{-e-f})+o(1)<0.
$$
In particular the diagonal is harmless. This proves conditional concentration.

### Completion

For a fixed second candidate the rows of $Q$ have so far been tested only toward $Q$. With high probability all hit $D$. They then realize hit 1, and can be split within $Y,Z$ by their vector of bits toward the individual marks of $F$. Split these classes and $D$ further by independent finite labels for demands. All pieces have linear size in $k$ with high probability. Require every $Q$ row to hit every $D$ piece and every $D$ row to hit every $Y$ piece. This costs $1-o(1)$, since the latter rows are already conditioned to hit $Y$ and the splits use independent bits or labels. Each $F$ row misses all the active sets.

The remaining rows are independent conditional on hitting $P,Q$. Separate as $R$ the ones missing $D\cup Z$. They must hit $F$ and $Y$. Split by the nonempty vector towards $F$. For each vector the expected count is asymptotic to $n2^{-(d+z+t)}=d$, and every such row hits all linear $Y$ pieces with high probability. These rows are $O_3$.

The bulk rows hit $D\cup Z$ and $Q$. For missed totals involving $R$, apply the binomial interval bound before revealing $R$, independently of splits of $D,Y,Z$. For a partial nonempty selection from the pieces of $D$, $Y$ or $Z$, the selected count in that group has variance of order $k$ from the independent labels and the bits to $F$. Check separation before imposing the high probability all-piece hit conditions. Otherwise the only unions of whole groups of size $k+O(1)$ are $D\cup Z$ and $Y\cup Z$, since $2\alpha<1$. Both are required to be hit. The finitely many $F$ positions change the totals by at most $t$. Apply [the completion argument](ROW_CONSTRUCTIONS.md#1-completion-and-the-order-of-conditioning) with the two required hits. Columns into $R$ and into the bulk were left fresh. Use Cauchy–Schwarz for completed second choices conditionally, then for completed first choices. This gives the fixed positive image.

## 6. Reproduction

Run the following from the repository root with assertions enabled.

```sh
python experiments/verify_row_reduction.py --replay
python experiments/local_rules.py --query '3/02/1/1'
python experiments/local_rules.py --query '3/0/1/1'
```

The [local rule audit](../experiments/local_rules.py) starts from all 65,535 nonempty exact supports. It propagates the maximum of zero, undecided and positive from subsets to supersets one row at a time, adding the empty rule separately. It verifies all 65,536 answers again by direct boundary containment. The [exact-support program](../experiments/row_sieve.py) has a separate `--query` interface using triples of membership mask, hit mask and demand. Its answer may be unknown. Finite checks include small word overlaps, first moments by direct enumeration, exterior counts and interchange of columns. The conditioning and estimates as $k$ grows remain hand proofs.
