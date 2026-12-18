# Two local tests with arbitrary letters

**Research draft for independent review.** We propose a finite counterframe theorem and a decision procedure for the fair almost sure logic with at most two distinct local diamond operands. Universal modalities and the number of propositional letters are unrestricted. The two tests may overlap. The exact fixed-test reduction is verified in Lean. The probability estimates in this paper and in the earlier classification are hand proofs. The unrestricted finite model property (FMP) remains open here.

## 1. Statement and capacity table

Every ordered edge of $G_n$, including each loop, is an independent fair bit. Write $U$ for the universal box. In the basic language expand boxes by duality. Count distinct operands of local diamonds throughout the formula, including inside other operands. Thus $\Diamond\Diamond p$ uses two tests. A **positive image** is a nonempty finite frame $D$ such that the probability of a surjective bounded morphism $G_n\twoheadrightarrow D$ has positive limsup. By [the finite-frame equivalence](../RandomKripke/AlmostSureFMP.lean) these are precisely the nonempty finite frames validating the entire almost sure logic with $U$.

**Claim.** If a formula with at most two tests is outside the almost sure logic, some positive image refutes it. Membership in this fragment is decidable.

Here is the stronger row statement used to prove the claim. Call the two truth sets $P,Q$, and write
$$
 X=P\setminus Q,\quad Y=Q\setminus P,\quad Z=P\cap Q,\quad O=(P\cup Q)^c .
$$
Use bits 1 and 2 for membership in $P,Q$, and for hitting them by an outgoing edge. A row consists of membership and hit masks. Thus $Y_2$ denotes points of $Y$ hitting $Q$ and missing $P$. A silent point hits neither. A code gives the four lists of hit masks for $O,X,Y,Z$, in order. In an **exact support** all listed rows must occur and no others may occur. Prescribe a positive lower bound, or demand, on each listed row.

For every fixed demand vector, either the probability of satisfying it tends to zero, or a positive image satisfies it. Pullback of valuations along a surjective bounded morphism preserves the support and cannot decrease any count. Thus the two conclusions are mutually exclusive. Free means every fixed demand vector has a positive image.

| Ordered exact supports | Zero even at one each | Free | One set of upper bounds | Two alternative sets of upper bounds |
|---|---:|---:|---:|---:|
| [Previous 65,449](PALETTE_CAPACITY.md#6-implication-for-disjoint-tests-and-finite-audit) | 36,655 | 28,712 | 82 | 0 |
| Last 86 | 40 | 2 | 38 | 6 |
| All 65,535 nonempty | 36,695 | 28,714 | 120 | 6 |

Bounds apply to the **demands**. A set of bounds is a conjunction. At least one alternative must hold. For example, `03/02/2/1` permits a positive image precisely when the demands for $O_0,X_0$ sum to at most two **or** the demand for $Y_2$ equals one. So one can separately raise either the $O_0$ or the $Y_2$ demand above one, but raising both is negligible. These alternatives matter even for deciding individual formulas.

### The last 43 supports up to exchange

Orient each [remaining support](../experiments/results/two_test_after_palette.txt) by exchanging $P,Q$ if necessary, so that $Z_1$ occurs. The following facts are checked by enumeration.

* $O$ has hit 3 and possibly 0. $Z$ has hit 1 and possibly 0.
* $X,Y$ are nonempty. $X$ has hits among 0 and 2. $Y$ has hits among 0, 1 and 2.
* If $Y_1$ occurs then $X$ has only hit 0.

Let $e$ be the number of rows present among $O_0,Z_0$. The answer is positive if at least one of the following conditions holds.

1. Both $X_2,Y_2$ occur and the **total silent demand** is at most two.
2. The **total demand in $Y$** is at most the bound in the table.

| Hit lists after orientation | Bound on total demand in $Y$ |
|---|---:|
| $Y$ has only hit 1 | $e$ |
| $Y$ has hit 1 and another hit | 0 |
| No $Y_1$, $e=2$, $X_2$ present | 2 |
| No $Y_1$, $e=2$, $X_2$ absent | 1 |
| No $Y_1$, $e=1$, $X$ has both hits 0 and 2 | 1 |
| Otherwise | 0 |

The table and the first alternative are sufficient and necessary together. See the [machine-readable list](../experiments/results/pair_capacity.txt). Each key in a dictionary is a membership digit followed by a hit digit. Omitted rows are unbounded, `[]` means zero and `[{}]` means free. A total limit of two on two compulsory rows reduces to one on each.

## 2. A first moment uniform in the sizes

Put $x=|X|$, $y=|Y|$, $z=|Z|$, $c=|O_0|$, $h=|Z_0|$, $m=x+y$, $f=c+h$, $s=m+z+c$. The $s$ points of $S=X\cup Y\cup Z\cup O_0$ are precisely the points missing at least one test. Write
$$
 D=2^x+2^y-1,\qquad w=D2^{-m-z},\qquad p=2^y/D.
$$
Let $B(n,w;s)$ denote the binomial point mass, zero outside its range. Among the $D$ words towards $X,Y,Z$ that miss at least one test, the numbers for hits $0,1,2$ are $1,2^x-1,2^y-1$. In particular $p$ is the conditional probability of missing $P$.

Let $a,b$ count allowed words for one $X,Y$ point, respectively. Ignore lower bounds within those groups for now. The expected count at these sizes, requiring all of $Z\setminus Z_0$ to hit 1, is
$$
 B(n,w;s)\,B(s,p;m+f)\,
 \binom{m+f}f\binom fc\binom my
 \frac{a^x b^y}{2^{y(m+f)}}.                                      \tag{1}
$$
Indeed choose $S$, then its partition into $X,Y,Z_0,O_0,Z_1$. Multiply by the conditional word probabilities. Factoring out $p^{m+f}(1-p)^{z-h}$ gives (1). The second binomial mass is an algebraic factor even if $Y_1$ is present. For specified counts within $X$ or $Y$, replace the corresponding power by the multinomial term. In particular each required silent position there contributes a single word.

### Summing over $z$

For fixed $x,y,c,h$, as $z$ increases, $s$ increases by one and $nw$ halves. We have $w\le3/4$ and
$$
 \sum_z \sqrt{s}\, B(n,w;s)\le C .
$$
Indeed in the central band $s/2\le nw\le 2s$ there are at most three indices and the binomial maximum mass is $O(s^{-1/2})$ by Stirling. Elsewhere the tail is $\exp(-\Omega(s))$. Without the weight, for fixed $x,y,c,h$, $\sum_z B(n,w;s)\to0$ by first discarding $s>M$ at cost $C/\sqrt M$, then taking the limit on the finite remainder.

Since $m+f>0$, $B(s,p;m+f)\le\min(1,sp)\le\sqrt{sp}$. Thus the product of the two masses summed over $z$ is at most $C\sqrt p$ and tends to zero for fixed other sizes. It suffices to give a summable majorant for the remaining factors times $\sqrt p$.

### Fixed $y$

Let $g=2^y-e$. If $g=0$ we have $y=1$ and both silent sites, already covered by condition 2. For $g>0$ summing over $f,c$ uses
$$
 \sum_{f\ge0}\binom{m+f}f(e2^{-y})^f=(1-e2^{-y})^{-m-1}.
$$
When $Y_1$ is absent, $b\le2^y$. Since $\sqrt p\le 2^{(y-x)/2}$, the result for fixed $y$ is at most a polynomial in $x$ times
$$
 \left(\frac{a}{\sqrt2\,g}\right)^x,
 \qquad a={\bf1}_{X_0}+(2^y-1){\bf1}_{X_2}.
$$
When $Y_1$ occurs, $a=1$. Fix the actual size $v=|Y_1|$. Its choices of words supply an additional factor at most $2^{vx}$, up to a constant depending on $y$. Thus the base becomes $2^v/(\sqrt2\,g)$. Neither base can equal one. For $y\ge3$, $2^y/(2^y-2)\le4/3<\sqrt2$. Checking $y=1,2$ gives exactly the small-side possibilities in condition 2, with $v=y$ necessary when $Y_1$ occurs. For all other fixed $y$ the sum tends to zero.

### Unbounded $y$

The following bounds justify summation over all sufficiently large $y$. When $Y_1$ occurs, use $a=1$, $b\le2^x+2^y$. Up to an absolute constant the bound after the $f$ sum is
$$
 \sqrt p\,\binom my (1-2^{1-y})^{-m-1}\, 2^{-xy}(1+2^{x-y})^y.
$$
For $x\le y/2$ the last parenthesis to power $y$ is bounded. Use $\binom my\le(2y)^x$ and sum geometrically. For $y/2<x<y$ the factor $2^{-xy}$ wins against $2^{O(y)}$. For $x\ge y$ replace the last two factors by $2^{y-y^2}$ and use $\sqrt p\le2^{(y-x)/2}$. The sum over $x$ costs at most $\exp(O(y))$ by the negative binomial identity above.

Suppose $Y_1$ is absent. Let $u$ be the number of silent points in $X\cup Y$. An upper bound for the last factors of (1), including $\sqrt p$ and summed over $c$ at fixed $f$, is
$$
 \sqrt p\,\binom my\binom mu 2^{-yu}
                 \binom{m+f}f(2^{1-y})^f .
$$
For $u+f\ge3$ sum by designating three silent positions. Equivalently take the third derivative of $(1+2^{-y}t)^m(1-2^{1-y}t)^{-m-1}$ at $t=1$ and divide by $3!$. This gives at most
$$
 C(m+1)^3 2^{-3y} A_y^{m+4},\qquad
 A_y=(1+2^{-y})/(1-2^{1-y}),
$$
apart from $\sqrt p\binom my$. The series converges. Indeed sum over $x$ with ratio parameter $A_y/\sqrt2$ and bound the cubic by three more derivatives. The exponential base in $y$ tends to
$$
 \frac{2^{-5/2}}{1-1/\sqrt2}<1 .
$$
For $u+f\le2$ outside condition 1, at least one of $X_2,Y_2$ is absent. If $Y_2$ is absent then $y\le2$. If $X_2$ is absent then $1\le x\le2$, $u\ge x$ and the factor $2^{-yu}$ beats the remaining polynomial. This finishes the summable bound. Dominated convergence proves necessity, including for arbitrarily large demands on the silent rows.

## 3. Positive means in the two ranges

We now construct bounded morphic images. All demands are fixed. Take $k=|Q|$, $n=k2^k$, $z=k-y$ and $s=k+x+c$. Denote $i=|X_0|$, $j=|Y_0|$. Vertices of one row are unordered. Count placements of **all** the row groups, with every remaining point of the sample assigned to $O_3$. The mean $\mu$ is (1) with the individual multinomial terms. In both constructions below $x=\Theta(\log k)$ and $y,c,h=O(x)$. The first mass in (1) is $\Theta(k^{-1/2})$, since
$$
 nw=k+k(2^y-1)2^{-x}=k+O(x),\qquad s=k+O(x).
$$

### Fixed side

Take $y$ equal to the total demanded in $Y$, at most the bound of condition 2. In the case $g=0$, $y=1$ and both $O_0,Z_0$ occur. Apply [the fixed marks criterion](ROW_CONSTRUCTIONS.md#2-a-fixed-number-of-marks) with a mark per demanded point of nonzero membership. Allowed words on the ordinary group are the $2^x$ words using only $X$. Forbidden exterior words are the nonempty subsets of $X$ or of the sole $Y$ mark, also $2^x$ in number. All marks are essential in at least one family, including every $Z$ mark, and there are nonzero words. This realizes all the prescribed demands, including any fixed number of $O_0$ points.

Now let $g>0$. Take $x\to\infty$, $\alpha=1/g$ and $k=\lfloor\alpha x 2^x\rfloor$. Put $\lambda=k2^{-x}$. Assign $c,h$ the nearest integers to $\lambda$ when their rows occur, zero otherwise. We allow a small change to the leading coefficient of $c$ below. Give $Y$ the exact requested counts. Write $v=|Y_1|$. Split $X$ between its allowed hits in proportion to their word counts, rounding to integers. If $Y_1$ is present then $X=X_0$.

For the mean at these proportions, assign positions in $S$ for $X,Y,O_0,Z_0$, leaving $Z_1$. There are $x+y+c+h=O(x)$ assigned positions, so replacing $(s)_{x+y+c+h}$ by $k^{x+y+c+h}$ changes the answer by $1+o(1)$. The ordinary $Z_1$ word probability contributes $\exp(-2^y\lambda+o(1))$. The prescribed $X$ split costs only a polynomial against the full $a^x$. Thus up to factors between $x^{-C}$ and $x^C$ the mean is
$$
 k^{-1/2}
 \frac{(a\lambda)^x}{x!}
 \frac{\lambda^c}{c!}\frac{\lambda^h}{h!}
 2^{vx}\exp(-2^y\lambda).
$$
Using Stirling gives
$$
 \frac{\ln\mu}x\longrightarrow \ln(a2^v/g)-\tfrac12\ln 2>0 .
$$
This is precisely the strict inequality found in Section 2. If $c$ is present, we may take $c/x$ tending to any constant in a sufficiently small interval around $\alpha$, by continuity of the Stirling rate. In all these cases $i+c=\Omega(x)$. Indeed either $X_0$ occurs with positive proportion or both silent sites are present.

### Both sides growing

Suppose condition 1 holds. There is no $Y_1$. Take exact demand counts $i,j,h,c$ on the silent rows, with $t=i+j+h+c\le2$. The groups $X_2,Y_2$ will grow. Use even $r\to\infty$ and set
$$
 y=r,\qquad x=5r/2,\qquad m=7r/2,\qquad k=m2^{x-y}.
$$
In (1), $sp=m+o(1)$ and the second mass at $m+c+h$ is $\Theta(m^{-1/2})$ by Stirling. The specified silent points cost $2^{-yt}$ up to polynomial factors, since $(1-2^{-y})^{m-i-j}=1-o(1)$. The number of splits of $m$ contributes $\binom my$. We get
$$
 \log_2\mu=r\big(F(5/2)-t-3/4\big)+O(\log r),
 \qquad F(u)=(1+u)\log_2(1+u)-u\log_2 u.
$$
The rate is positive even at $t=2$, as $7^{14}>2^{15}5^{10}$. Both constructions have $\mu\ge\exp(\epsilon x)$ for some fixed $\epsilon>0$.

## 4. Pair estimates

Let $N$ be the count for either construction of positive exponential rate in Section 3. We show $\mathbb E N^2=O(\mu^2)$. Each placement is determined by its labelled partition of $S$. Conditioned on success of one specified placement, rows are independent. In every row of $S$ all bits to $Z$ vanish. A hit-1 row has a nonempty word on $X$ and avoids $Q$, a hit-2 row has a nonempty word on $Y$ and avoids $P$. Silent rows avoid their union. The $O_3$ rows hit both. All other bits are fresh.

### Overlaps away from equal $Q$

Use primes for the second placement. Write $H=|S\cap S'|$, $J=|Q\cap Q'|$, $l=k-J$. If $H=0$ the two tests use disjoint columns. The fraction of pairs at overlap $H>0$ is at most $(Ck^2/n)^H$. Write $b_*$ for the number of shared forced zero entries. We have
$$
 b_*\le \min(H^2,H(J+2x)).
$$
The second bound uses $(P\cup Q)\cap(P'\cup Q')\subseteq(Q\cap Q')\cup X\cup X'$. Drop positive requirements on $S\cup S'$ in the joint probability. Their cost relative to the individual probabilities is at most $\exp(O(x))$, since $k2^{-x}=O(x)$, only $O(x)$ rows have hit 2 and the exterior hits here cost $1+o(1)$. For rows outside the union the probability of a double failure is at most $4\min(2^{-k},2^{-2k+H})$ by considering the two choices of missed test on each side. The ratio of joint to product probability is therefore bounded by
$$
 2^{b_*}\exp\left(O(x)+O(n\min(2^{-k},2^{-2k+H}))\right).
$$
The sum for $1\le H\le k/2$ is negligible. For $H>k/2$ and $l\ge 10\log_2 k$ use $2x\le4\log_2 k$ for large $k$. The bound per $H$ is at most $(Ck2^{-l+2x})^H\exp(O(k))$ with $l$ replaced by its lower bound.

For $0<l<10\log_2 k$ condition on a specified first success. Select the retained vertices and the new groups for the second placement. If $u$ members of $S'$ are outside $S$, there are at most
$$
 n^u \exp(O((\log k)^2))
$$
choices. Indeed $u\le l+x+c$, and all choices except the ordinary $Z'_1$ group concern $O(\log k)$ vertices or omissions. Each new exterior member must miss $Z'$ of size $k-y$ at cost at most $2\cdot 2^{-k+y}$ per row. At least $k-O(\log k)$ retained vertices of $Q$ are ordinary $Z_1$ in both placements. On each such row, missing all $l$ new columns of $Q'$ costs at most $2^{-l}/(1-2^{-x})$, even if some of them were in $X$. These rows are distinct from the $u$ new ones. Since $n2^{-k+y}=k2^y$ is polynomial in $k$, summing gives at most
$$
 \exp(O((\log k)^2))\,2^{-k+O(\log k)}=o(1)
$$
conditional expected partners.

### The same $Q$, without $Y_1$

The set $F$ of exterior misses of $Q$ is fixed by $Q$ and equals $X_0\cup O_0$. Inside $Q$ the rows hitting $Q$ are precisely $Y_2$, so this set too is fixed. Put $d=|X'\setminus X|=|X\setminus X'|$ and let $u$ new members come from outside $Q\cup F\cup X$. They are original $O_3$ points. The other new members come from $O_0$.

Choose the deletions and the new members of $F$ that join $X'$, at cost at most $(C x)^{2d}$. The choices of $Y'_0,Z'_0$ require care. Among the original $Z_1$ vertices only those with no hits on $X\cap X'$ can join these groups. Their count $L$ is binomial, given the deletions, with mean at most
$$
 k(2^d-1)/(2^x-1) \le C x\,2^d .
$$
The potential pool also includes $j+h$ old silent members of $Q$. For each choice of $Y'_0$, $Z'_0$ is determined on success by the rows of $Q$ missing $X'$ outside $Y'_0\cup Y_2$. We may ignore the latter test in the bound. Thus at most $(1+j+h+L)^j$ choices have to be paid for. Here $j\le2$ is fixed, $h=O(x)$ and the expected factor is $O((1+x)^j 2^{jd})$ by the first two binomial moments. This uses only rows of the old $Z_1$.

All rows of $F\cup Y_2$ have to miss the $d$ new columns of $X'$, at cost $2^{-d(|F|+|Y_2|)}$. These bits were fresh, including those into the old $O_0$. Each of the $u$ new exterior points has to miss $X'\cup Z'$ at cost at most $2\cdot2^{-x-k+y}$ given the original exterior hits. These rows are separate from the previous tests. Paying $n^u$ for their identities leaves a factor at most $(C x)^u$ because $k2^{y-x}=O(x)$. Once $X'$ is specified, $X'_0=X'\cap F$ and $O'_0=F\setminus X'$ are determined.

In both regimes $|F|+|Y_2|=\Omega(x)$, by the last observation in the fixed-side mean or by $|Y_2|=r-j$ in the growing regime. The sum over $d\ge1$ is bounded by a polynomial in $x$ times a vanishing geometric series with ratio at most $(Cx)^3 2^{j-\Omega(x)}$. At $d=0$ the number of possibilities is at most polynomial. This is $o(\mu)$.

### The same $Q$, with $Y_1$

Here $Y=Y_1$, $y=1$ or $2$, $X=X_0$ and $F=X\cup O_0$. The case $g=0$ was dealt with by the earlier fixed marks argument. For $d$ changes in $X$ the cost including choices is bounded by $(C x)^{2d}2^{-|F|d}$ as before. Write $b=|Y'\setminus Y|$. There are at most $C k^b$ choices and $Z'_0$ is determined by $X',Y'$ and the graph. For an original exterior point outside $Q\cup F$, consider a nonempty word on $Q$ supported on $Y'$ but not on $Y$, and a miss of $X'$. This satisfies the original exterior tests, as it hits the old $Z$, and fails the new ones. Hence the conditional probability that all exterior rows pass is at most
$$
 \exp\left(-(n-k-|F|)2^{-k-x}(2^y-2^{y-b})\right).
$$
For $b>0$, $\alpha(2^y-2^{y-b})>b\ln2$. Indeed for $(y,\alpha)=(1,1)$ the left side is 1. For $(2,1/2)$ the values are 1 and $3/2$. Since $\ln k=x\ln 2+O(\ln x)$, these terms vanish after summation. The $b=0$ contribution is bounded. This finishes the second moment proof.

It remains to complete a specified placement with probability bounded away from zero. Then the expected number of completed placements is at least a fixed fraction of $\mu$ and its second moment is at most $\mathbb E N^2$. Cauchy–Schwarz gives a positive lower bound on existence. Independent random labels or choices used in completing a placement may be included in this argument.

## 5. Completion to a fixed finite image

We detail the sizes because the existence of placements alone would not give the FMP. A piece in the final partition must have constant membership, and its points must hit exactly the same pieces. The map to the pieces, with the induced edge relation, is then a surjective bounded morphism. Split into enough pieces to meet each fixed demand. All numbers of pieces below are bounded independently of $k$. Thus some fixed target has positive limsup, by the finite union bound along the constructed subsequence.

Use $G=Z_1$. Distinguish the other points of $S$ as small groups. Among exterior $O_3$ points let $R$ be those missing $G$. The rest are called bulk points. Their only conditioning is to hit $G$, since this already gives hit 3. All statements about completion are conditional on a specified placement.

### The fixed side

Keep each $Y$ point as a singleton. The other small groups $X_0,X_2,Z_0,O_0$, when present, have sizes proportional to $x$. Split $X_2$ by its exact nonempty word on $Y$. The proportions converge in probability to the uniform proportions on those words. Subdivide each growing small group into enough pieces in fixed positive proportions by order. Their sizes divided by $x$ converge to positive constants. All required small-group behaviour can be imposed with probability tending to one. Specifically the silent groups have no arrows to $P\cup Q$, all $X_2$ and $Y_2$ rows hit only $Y$ there, and $Y_1$ rows, when present, hit every $X$ piece. Every small row hits every $O_0$ piece with high probability by fresh bits. Singleton rows may use any permitted word. Every small row misses $G$.

Split $G$ by all hits on small pieces and by finitely many independent labels. It misses $Q$, must hit $X$, and has unrestricted bits into $O_0$. For a permitted signature, let $H_X$ be the total size of the $X$ pieces hit and $M_O$ the total size of the $O_0$ pieces missed. Its expected count, given the small partition, is within fixed positive factors of
$$
 x\,2^{H_X-M_O}.
$$
Indeed $|G|\sim k\sim\alpha x2^x$ and the probability to miss a specified union of pieces is two to the negative of its size. Required hits on nonempty pieces cost bounded factors. Likewise split $R$ by hits on all small pieces. Its expected counts among all exterior points are within fixed positive factors of
$$
 x\,2^{H_X+H_{Z_0}-M_O},
$$
where $H_{Z_0}$ is the size of the $Z_0$ pieces hit. Here $n2^{-|G|}=k2^{y+h}$ and $y$ is fixed. A permitted signature must hit $P$ through $X$ or $Z_0$.

In both expressions the positive terms have positive limiting sum after division by $x$. With no $O_0$ the exponents are already separated from zero by order $x$. Otherwise choose the leading coefficient of $c$ last, keeping the subdivision proportions within $O_0$ fixed. For each nonempty selection of missed $O_0$ pieces, only finitely many constants could give equality in either expression. Avoid these constants in the interval of positive first moment rate. Now every cell of $G,R$ is absent or has size at least $k^\delta$ with high probability for some $\delta>0$. This follows from Markov's inequality and binomial tails, since $x$ is comparable to $\log_2 k$. The labels ensure enough $G$ pieces.

### Both sides growing

Keep the $t\le2$ silent points as singletons. Split $X_2,Y_2$ by outgoing bits to the $j+c$ points of $Y_0\cup O_0$. Refine each word by independent labels from a sufficiently large fixed alphabet. We can first work with unrestricted words on $Y$ for these rows. The probability any such row misses all of $Y$ is $O(r2^{-r})$, so restoring the condition changes high-probability estimates by $o(1)$. Write $b=2^{j+c}\in\{1,2,4\}$. Before refinement the sizes divided by $r$ converge to $5/(2b)$ for each $X_2$ word and $1/b$ for each $Y_2$ word. Bits to $Y_2$ are fresh after the split. Every $X_2,Y_2$ point hits every $Y_2$ piece with high probability. The small groups now have all required hits to one another and all miss $G$.

For subsets of the growing pieces let $H_X,H_Y$ denote total sizes hit in $X_2,Y_2$. Choose the positive refinement probabilities separately for each group and each word so that, in limiting units of $r$,

* $H_X$ never equals 1,
* $H_X+H_Y$ equals 1 only for no $X_2$ and all $Y_2$ pieces,
* when $b\le2$, $H_X+H_Y$ never equals $11/4$.

Indeed any partial selection within a word gives a proper affine hyperplane to avoid in the product of probability simplices. For unions of whole words the sum is $(5a+2d)/(2b)$ for $0\le a,d\le b$. Direct substitution for $b=1,2,4$ proves the first two assertions. For $b=1,2$ it cannot equal $11/4$. There are finitely many selections, giving linear separation in all strict comparisons with high probability.

Split $G$ as before. Each permitted signature has mean within fixed factors of
$$
 m\,2^{H_X-r}.
$$
This uses $k=m2^{x-r}$ and $i=O(1)$. Each initial signature of $R$, by hits on all small pieces including singleton bits, has mean within fixed factors of
$$
 m\,2^{H_X+H_Y-r}.
$$
Here and below the means for $R$ are counts among the exterior rows, using $|G|=k-r-h$. Therefore the only signatures needing extra attention in $R$ miss all of $X_2$ and hit all pieces of $Y_2$. Call these cells $C$. They require a hit on $X_0$ or $Z_0$, so they occur only if $i+h\ge1$ and then $j+c\le1$. For **each** permitted vector of singleton bits the expected count is asymptotic to
$$
 n2^{-|G|-(x-i)-(i+j+c+h)}=m2^{-j-c}.
$$
The all-pieces hit on $Y_2$ costs $1-o(1)$. Thus each $C$ cell has size $(7/(2b)+o(1))r$ with high probability, where $b=1$ or $2$.

Every row of $G$ hits every $C$ cell with high probability because $\log_2 k=3r/2+O(\log r)$ and $7/(2b)\ge7/4$. The small rows and $C$ rows themselves hit every $C$ cell with high probability as well. The cells used only exterior bits into $S$, so these columns are fresh. For all other $R$ rows **refine** by hits on the $C$ cells. Given their identities and sizes, the other exterior rows are independent conditional on avoiding those signatures. The estimate for each noncritical signature acquires an additional factor within constants of $2^{-M_C}$, where $M_C$ is the total size missed in $C$. The old exponent was at most $(5/2+o(1))r$. Missing a cell of weight $7/2$ or two of weight $7/4$ makes it negative by a linear margin. Missing one of weight $7/4$ would reach equality only at total hit weight $1+7/4=11/4$, already excluded. All other comparisons were strict. Hence each refined cell outside $C$ and each $G$ cell is absent or larger than $k^\delta$ with high probability. The $C$ cells stay as separate pieces.

### The bulk in both regimes

The total size of $R$ is polynomial in $k$ with high probability, since $n2^{-|G|}=k2^{y+h}$ is polynomial. Call the $R$ pieces outside $C$ large, taking $C$ empty in the fixed-side case. All columns into large $R$ pieces are fresh. With high probability every nonbulk row hits every such piece, by the lower bound $k^\delta$ and a union bound. The tests of fresh hits can be imposed after the following size estimates.

A bulk row is classified by the pieces it hits in $S\cup R$. It must hit a $G$ piece, and its signature probability is within fixed factors of $2^{-M}$ for total missed size $M$. With high probability every possible such total is outside the interval of radius $8\log_2 k$ about $\log_2 n$.

* If no large $R$ piece is missed, hitting a $G$ piece saves at least $k^\delta$ against $|S|+|C|=k+O(\log k)$.
* For a nonempty selection of large $R$ pieces use their counts **before** revealing all exterior identities. Condition on the small split, the split of $G$, and, where applicable, the identities of $C$ cells only. The selected total has a binomial law from the remaining exterior rows. Its cell probability is $o(1)$ and, for any selection of potentially abundant cells, its variance is at least a constant times $k^\delta$. The maximum atom bound is $O(k^{-\delta/2})$. Negligible cells can be discarded by Markov's inequality. The old sizes from $S,C$ are fixed in this conditioning. No test of hits from $G$ or the other active groups into the large pieces has been used to bias the cell counts.

There are only boundedly many lists, so the separation follows. After identifying the $R$ cells the bulk rows are independent conditional on hitting $G$, which automatically avoids all $R$ signatures. Thus each bulk class is absent or exceeds $k^3$ with high probability. The class hitting everything is abundant and can be split for exterior demands. All columns into bulk classes are fresh, so every row hits every resulting bulk class with high probability. This proves the required equality of successor images and completes the construction.

## 6. From arbitrary demands to the logic

For every $d$, let the $d$-test FMP mean that each formula with at most $d$ distinct local operands outside the almost sure logic has a finite counterframe validating the whole logic. In this statement the language has $U$. Let the atomic version restrict local operands to the first $d$ letters, with any additional letters allowed elsewhere.

[The Lean module](../RandomKripke/TestFragment.lean) proves two unconditional equivalences for every $d$.

* The $d$-test FMP is equivalent to its atomic version.
* Both are equivalent to `colouredPrinciple (allTests d)`. For any fixed finite colour bound, with high probability every assignment of $d$ tests and auxiliary colours on the sample has exactly the same set of triples (membership, hit, colour) as some assignment on a positive image.

For necessity, observe the $d$ atoms and their diamonds, together with auxiliary atoms naming colours. The existence of each possible Boolean pattern can be tested by the dual of $U$, using no new local operand. Specifying which patterns occur forces exact agreement in both directions. There are finitely many such descriptions at each fixed colour bound, so almost sure validity can be used simultaneously. For sufficiency, colour the sample by truth vectors of subformulas. Copying the triples gives a valuation on the positive image preserving truth by induction, including universal boxes. The equivalences concern the FMP for the entire fragment. They do not assert an individual formula translation that preserves the operand count by simple substitution.

For $d=2$ the row statement in Section 1 implies the coloured principle. Demand one point for each different auxiliary colour on a row. For a given bound on colours there are finitely many possible demand vectors. The probability of seeing any excluded one tends to zero by the finite union bound. For each remaining vector place its colours on distinct points in a positive image with the required multiplicities, reusing an allowed colour on any surplus points of that row. The two sets of triples are equal. This supplies the premise of `all_pair_fmp`. The claim also gives finite counterframes for basic formulas in the fragment since they are a sublanguage. No uniform bound on the counterframe size as the number of letters grows is claimed.

### Decision procedure

[The solver](../experiments/pair_capacity.py) uses the [earlier Boolean search](../experiments/palette_capacity.py) with the complete list of admissible multiplicities. Guess the truth values of all $U$ subformulas. For each letter valuation and each hit mask, evaluate the two operands and the goal. The results for the operands specify the membership mask. Discard any letter vector on which a guessed true universal requirement fails. Record the guessed false universal requirements refuted at that vector and whether the goal fails there. If the two listed operands are identical, the two hit bits must agree.

Try every exact support and each permitted set of bounds separately. On each row at least one vector must be selected. A bounded row can use up to its bound of distinct vectors. On unrestricted rows all feasible vectors may coexist. Vectors on the same row covering the same witnesses are interchangeable. It suffices to try maximal selections on the bounded rows because adding permitted vectors never loses a witness. Accept a failure if every guessed false universal and the failure of the goal have witnesses. A realization on a positive image assigns the selected vectors and reuses a vector of the same row on extra points. Structural induction proves correctness even for nested local operands. Conversely any countervaluation outside the negligible exceptional event yields a selection in the search. The output is a row certificate with letter bits, without an adjacency matrix.

### What remains finite for an arbitrary fixed number of tests

There is a general consequence even without the two-test estimates. **For each fixed $d$ the almost sure logic restricted to $d$ tests has a decision procedure in the nonuniform sense.** This existence statement supplies no algorithm to obtain the necessary constants from $d$. It also does not prove the FMP for that fragment.

Indeed each of the finitely many exact supports $T$ has two sets of positive integer demand vectors.

* $A_T$ consists of demands met with positive limsup probability in the sample.
* $I_T$ consists of demands met on some positive image.

Both are closed downwards, and $I_T\subseteq A_T$. Each is a finite union of sets given by coordinate upper bounds, possibly leaving some coordinates unrestricted. To prove this, every infinite sequence in a finite product of positive integers has an infinite coordinatewise nondecreasing subsequence. For one coordinate, take an infinite constant subsequence if possible, otherwise choose successively larger terms. Repeat in the remaining coordinates. Hence the upward closed complement has only finitely many minimal vectors. Every vector in the complement lies above one of them by finite descent. Avoiding a minimal vector $v$ requires that some coordinate $i$ have demand at most $v_i-1$. Distribute these finitely many disjunctions and discard inconsistent alternatives to obtain the assertion, including the empty and unrestricted cases.

The Boolean search above with the finite data for $A_T$ decides the almost sure fragment. For a fixed formula there are finitely many witness selections, so positive limsup of the union is equivalent to positive limsup for at least one selection. This argument does not need images. For $I_T$ the same search tests for a counterexample validating the whole logic. In particular the following are equivalent at each $d$.

1. The $d$-test FMP with $U$ holds.
2. $A_T=I_T$ for every exact support.
3. Every minimal demand vector excluded from $I_T$ has realization probability tending to zero.

For $1\Rightarrow2$, express the support by a universal disjunction of atomic rows and require each demanded copy by an existential global assertion with a distinct auxiliary colour on that row. Make the colours mutually exclusive by using different Boolean words. Failure of the negation has positive limsup exactly for $A_T$. A finite counterframe as in 1 puts the vector in $I_T$. The converse is the coloured argument above, and 3 is the minimal-vector test for inclusion. Thus at fixed $d$ a finite family of probability exclusions suffices once the image bounds are known. Obtaining those bounds and proving the exclusions uniformly in $d$ remain separate problems.

## 7. Reproduction and checks

Run from the repository or extracted review directory with Python 3.11 or later and assertions enabled. The first command requires Lean 4.36.0 and includes the previous checks.

```sh
python experiments/verify_pair_capacity.py --replay
python experiments/pair_capacity.py
python experiments/pair_capacity.py --rows '[[0,0,2],[0,3,1],[1,0,1],[1,2,1],[2,2,1],[3,1,1]]'
python experiments/pair_capacity.py --rows '[[0,0,2],[0,3,1],[1,0,1],[1,2,1],[2,2,2],[3,1,1]]'
python experiments/pair_capacity.py --query '{"tests":["p",["dia","p"]],"formula":["or",["U",["not","p"]],["dia",["dia","p"]]]}'
```

The row inputs are membership, hit, demand triples. The two examples return `positive` and `zero`. The formula expresses that if $p$ occurs then it is reachable in two steps from every point. The solver returns almost sure validity. Syntax uses nonempty string letters and prefix arrays `not`, `and`, `or`, `dia`, `U`. Supply two entries under `tests`, repeating an operand if needed.

The audit checks exchange of the predicates on all 65,535 nonempty supports, reconstructs all 65,536 allowed-family answers against the previous minimal rules, and checks all 103,194 assignments of demands clipped at three on the 86 residual supports against the rate tests. Three suffices for this finite comparison since no proposed bound exceeds two. It also compares (1) with direct row-word counts in 486 small instances, tests the integer inequalities for the growing groups, and exercises nested tests and both alternatives of the sample support. The probability estimates, including the overlap and completion steps, remain subject to independent mathematical review.
