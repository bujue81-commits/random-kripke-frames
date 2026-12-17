# Two finite images for the oscillating MODAL-KERNEL formula

**Research draft.** The probability argument below is a hand proof. [Lean](../RandomKripke/MarkedKernel.lean) verifies the conversion to a marked set, both target countervaluations and the implication from positive image probability along a subsequence to a finite countermodel. The [finite checks](../experiments/as_fmp_audit.py) exercise the edge conventions and overlap factors. Independent review of the asymptotics is needed.

## Statement

Use the formula displayed as MODAL-KERNEL in [Goranko (2020), p. 262](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=14), attributed there to [Le Bars (2002)](https://doi.org/10.1109/LICS.2002.1029831). With $B$ denoting either $\Box\Box$ or the universal box, write

$$
\eta=(\neg p\land q\land B((p\lor q)\to\neg\Diamond(p\lor q)))\to\Diamond\Box\neg p.
$$

In the random labelled frame $G_n$ each ordered pair, including each loop, is present independently with probability $1/2$. Write $G\twoheadrightarrow F$ for a surjection satisfying equality of successor images at every point. Let $E_r$ denote $G_n\twoheadrightarrow F_r$ for the frames below.

**Claim.** In both languages,

$$
\Pr\big(\{G_n\not\models\eta\}\mathbin{\triangle}(E_{10}\cup E_{12})\big)=o(1).
$$

Both targets have image probability tending to one along suitable subsequences. Consequently each is a finite frame validating the entire almost sure logic and refuting $\eta$. This addresses the finite model property for this particular formula. The nonconvergence of validity probability is the earlier result of Le Bars.

## Which direction is the edge?

On a two-step universal frame failure means there are a marked vertex $x$ and a nonempty set $P$ excluding $x$ such that $S=P\cup\{x\}$ has no internal edges and every successor of $x$ hits $P$. Indeed take $P$ to be the truth set of $p$ and retain only $x$ from $q$. Conversely set $q$ true just at $x$. The two-step condition fails with probability at most $n^2(3/4)^{n-2}$ for $n\ge2$.

The forbidden event outside $S$ is **$x\to y$ and $y$ misses $P$**. Reversing that first arrow gives the different marked-set problem in [Small Central, Section 2](SMALL_CENTRAL.tex). Some moment estimates agree, but here disjoint candidates share coordinates.

## The two targets

The special points are $X,P,C_0,C_1$ with indices $0,1,2,3$. The other points are $D_{J,b}$, with $b=0,1$ and $J$ equal to $\varnothing,\{0\},\{1\}$ in the ten-point target. Include $J=\{0,1\}$ as well for twelve points. The pairs have indices $4/5,6/7,8/9,10/11$ in that order.

Every row hits **every** $D$ point. The table specifies the remaining edges.

| Source | $X$ | $P$ | $C_i$ |
|---|---|---|---|
| $X$ | no | no | no |
| $P$ | no | no | yes |
| $C_b$ | iff $b=1$ | no | yes |
| $D_{J,b}$ | iff $b=1$ | yes | iff $i\notin J$ |

Point 5 is a two-way centre. The valuation $q=\{X\},p=\{P\}$ gives failure at $X$. Validity passes to surjective bounded-morphic images, so either image implies failure without any assumption on the source.

## Counting marked sets

Let $k=|S|\ge2$, $q_k=2^{-k}$, $\lambda=nq_k$ and $Y_k$ count marked witnesses. For each candidate the inner square is empty with probability $2^{-k^2}$. Each outside vertex independently violates the test with probability $q_k$. The mean is

$$
\mu_k=k\binom nk2^{-k^2}(1-q_k)^{n-k}
\le e k\,e^{-\lambda}\lambda^k/k!
\le C\sqrt{k}\exp[-k(a-1-\ln a)],\qquad a=\lambda/k .
$$

Here and below logarithms without a base in exponential estimates are natural. The first bound uses $kq_k\le1$. Outside $|a-1|\le k^{-1/3}$ the bound is summable in $k$, since the exponent is at most $-c k^{1/3}$ for large $k$. For each fixed $k$ the mean tends to zero. Hence the expected total outside this range tends to zero. At most one $k$ lies inside for large $n$, because $a$ decreases by a factor greater than two per increment. It suffices to work on sequences with such a $k$, necessarily tending to infinity. Write $Y,\mu,q$ for $Y_k,\mu_k,q_k$. We have $\log_2 n=k+\log_2 k+o(1)$.

### A second moment when the mean diverges

For candidates $(S,x),(T,z)$ let $j=|S\cap T|$ and let $p_j$ be its hypergeometric probability for independent uniform sets. The shared zero square saves a factor $2^{j^2}$. Drop all outside tests within the union. At a vertex $y$ beyond the union, both violations require the edges from the marks and the absence of edges from $y$ to $(S\setminus\{x\})\cup(T\setminus\{z\})$. If $x=z$ their probability is $q^2 2^j$. For different marks it is at most that quantity. Different exterior $y$ use disjoint coordinates. Dividing by $(1-q)^{2(n-k)}$ and using $kq+nq^2=o(1)$ bounds each normalized contribution for $j<k$ by

$$
p_j 2^{j^2}\exp(\lambda 2^{j-k}+o(1)).
$$

The error is uniform in $j$. At $j=0$ the bound is $1+o(1)$, which suffices without claiming independence. For $1\le j\le k/2$, use $p_j2^{j^2}\le(k^2 2^{k/2}/n)^j$ and the exponential factor is $1+o(1)$. For $k/2<j<k$, put $d=k-j$, $I=\binom nk2^{-k^2}$. Then

$$
p_j2^{j^2}=I^{-1}\binom kd\binom{n-k}d2^{-2kd+d^2}
\le I^{-1}(kn2^{-3k/2})^d .
$$

Here $\ln I=k+o(k)$ by Stirling, and the exponential factor is at most $\exp(k/2+o(k))$. Both overlap sums vanish. For the same set with different marks, joint violation has probability exactly $q/4$. The normalized contribution is at most $I^{-1}\exp(\lambda/4+o(1))=o(1)$. Identical candidates contribute $1/\mu$. Thus

$$
\operatorname{Var}Y/\mu^2\le o(1)+1/\mu .
$$

## Completing one typical witness

Condition on one specified witness. Put into $C_b$ those $y$ outside $S$ that miss $P$ and have hit bit $b$ towards $x$. Then $x$ misses $C_0\cup C_1$. Each outside vertex belongs to each particular $C_b$ with probability $q/(2(1-q))$ independently across vertices. Thus $t=|C_0|+|C_1|$ is binomial with mean $\lambda+o(1)$ and variance asymptotic to $k$. With conditional probability $1-o(1)$,

$$
k/3\le |C_i|\le 2k/3,\qquad
|t-\log_2 n|\ge4\log_2 k.
$$

The first assertion follows from concentration about $k/2+o(k)$. For the second, the largest atom of this binomial law is $O(k^{-1/2})$ by Stirling, so the discarded interval costs $O(\log k/\sqrt{k})$.

Condition further on the identities of both $C$ sets satisfying these inequalities. Every remaining exterior vertex hits $P$. Classify it by its bit $b$ towards $x$ and the set $J$ of the $C_i$ it misses. These choices are independent across exterior vertices. The bit is fair and the two miss probabilities are $2^{-|C_i|}$ independently. They use columns of $C_i$ in exterior rows and the bit towards $x$, leaving the columns of exterior vertices available for the final tests.

* For $J$ empty or a singleton, every class has mean at least $c n2^{-2k/3}$. With probability $1-o(1)$ each size exceeds $k^3$.
* For $t\ge\log_2 n+4\log_2 k$, the expected total missing both sets is at most $k^{-4}$. With probability $1-o(1)$ there is no such class, giving the ten-point case.
* For $t\le\log_2 n-4\log_2 k$, each class missing both has mean at least $k^4/3$. With probability $1-o(1)$ both sizes exceed $k^3$, giving the twelve-point case.

The size estimates use binomial concentration. Rows of $P,C_0,C_1$ hit both $C$ sets except with probability $O(k2^{-k/3})$, since these entries have not been tested. Every row hits every required exterior class except with probability at most $8n2^{-k^3}=o(1)$. In particular, conditioning on a row $y$ hitting $P$ leaves the bit $x\to y$ free. This explains why the last bound also holds for the marked row. The partition now has exactly the successor sets in the table.

## Passing from a candidate to existence

The expected number of witnesses that fail this construction is $o(\mu)$. Along subsequences where $\mu$ stays bounded, Markov's inequality makes the probability of any failed construction tend to zero. Along subsequences where $\mu\to\infty$, the second moment gives $Y/\mu\to 1$ in probability, and Markov gives a vanishing proportion of failures. These cases suffice since every sequence has a further subsequence of one of the two kinds. Together with the negligible off-scale contribution and the two-step estimate, this proves the symmetric-difference claim.

For explicit subsequences take

$$
n_\pm(k)=\left\lfloor 2^k\left(k\pm\tfrac12\sqrt{k\ln k}\right)\right\rfloor .
$$

Stirling and the expansion of $a-1-\ln a$ at one give $\mu\sim k^{3/8}/\sqrt{2\pi}$ on both. The displacement of the mean of $t$ from $\log_2 n$ dominates $\sqrt k$ and $4\log_2 k$. With probability $1-o(1)$ conditional on a specified witness, the plus subsequence gives the ten-point construction and the minus subsequence gives the twelve-point construction. Applying the diverging-mean argument separately gives the claimed positive subsequences. Along $n=3k2^{k-1}$ there is no eligible scale for large $k$, so the failure probability tends to zero.

This example shows why the [finite-image criterion](ALMOST_SURE_FMP.md) must allow positive limsup. Requiring probability tending to one for every formula outside the almost sure logic would force a zero-one law.
