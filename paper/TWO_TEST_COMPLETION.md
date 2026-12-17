# Finite counterframes for one letter and two local tests

**Research draft for independent review.** This note completes the [earlier finite reduction](TWO_TEST_TABLES.md) under the hand estimates below and in the cited project notes. The [Lean proof](../RandomKripke/TwoTestTables.lean) is conditional on the probabilistic table principle. The [finite audit and decision procedure](../experiments/two_test_decision.py) check the case split and the proposed finite images. Neither verifies the asymptotics.

## 1. Statement and scope

In the labelled directed model each ordered pair, including each loop, is an independent fair bit. Write $G_n$ for the frame and $A$ for the set of formulas whose probability of validity tends to one. Validity quantifies over all points and valuations. The language has Booleans, local diamond and the universal box $U$. Count distinct local diamond operands syntactically after expanding local boxes by duality.

**Claim.** For every formula $a$ with one propositional letter and at most two distinct local operands, if $a\notin A$ there is a single finite frame $D$ **on at most 748 points** such that

$$
D\not\models a,\qquad
\limsup_n\Pr(G_n\twoheadrightarrow D)>0,\qquad
D\models A.
$$

The arrow denotes a surjective bounded morphism. Membership in $A$ is decidable on this fragment. Universal boxes may nest arbitrarily. Replacing each $U$ by two local boxes also preserves the conclusion, counting operands before this translation. A single letter and two tests already allow failure probability with zero liminf and positive limsup (Section 8).

### Table principle

For two arbitrary subsets $P,Q$, encode membership at a vertex by $m=1_P+2\cdot1_Q$ and hits by $h=1_{\Diamond P}+2\cdot1_{\Diamond Q}$. A support table records exactly the pairs $(m,h)$ occurring, without multiplicity. Require the second membership bit to be a function on the support of the first membership and first hit bits. This is the only dependency used. In `03/13/-/0` the successive slots give the hits for $m=0,1,2,3$ respectively. A dash means no such point.

**Table principle.** With probability tending to one, *every* such support on $G_n$ occurs on some fixed finite frame of positive image limsup. One frame per recurrent support suffices. Here “recurrent” means the probability of realizing the support has positive limsup.

This implies the claim. Order the two operands $p,q$ by size, so $p$ contains no local diamonds and the only possible inner local operand in $q$ is $p$. Use the letter for padding if necessary. On a fixed countervaluation in a two-step universal frame, if $p$ is nonconstant take its truth set as $P$. The letter is $P$ or its complement, since universal subformulas have constant truth values. When $p$ is constant take the letter as $P$. The constant operand test then has constant hit bit by seriality. In either case take $Q$ to be the truth set of $q$. The dependency follows by induction. In the constant case $Q$ is a function of the letter alone.

On a frame realizing the same table assign the letter with the original polarity. Induction matches all subformula truths at any two points with matching rows, using both directions of support coverage for $U$. The new frame is serial because positive image limsup implies a two-way centre. This argument is formalized as `two_test_fmp_of_tables`. Two-step universality holds with high probability. For transfer of full validity and the double-box translation see [the finite-image criterion](ALMOST_SURE_FMP.md).

Of the 2,400 candidate tables the earlier sieve gives 2,151 negligible cases and 220 recurrent ones. The 29 remaining tables are numbered in the [order of the earlier list](TWO_TEST_TABLES.md#5-cases-left), reading across rows. Here is the rest of the partition.

| Cases | Disposition in this draft | Section |
|---|---|---|
| 1 | two distinguished points, negligible | 2 |
| 4, 7, 10 | two independent layers, negligible | 2 |
| 11, 12, 13, 16, 20, 21, 22, 25 | multinomial bounds, negligible | 3 |
| 2, 3, 6, 8 | finite second layer, recurrent | 4 |
| 5, 9, 28 | marked-kernel images, recurrent | 4 |
| 14, 15, 17, 27 | construction D, recurrent | 5–7 |
| 18, 19, 29 | construction B, recurrent | 5–7 |
| 23, 24, 26 | construction C, recurrent | 5–7 |

This gives **2,163 negligible and 237 recurrent**. There are finitely many tables, so excluding the negligible ones simultaneously costs $o(1)$. A fixed image realizing a table also gives its realization on any source frame by pullback of both sets.

## 2. Four exclusions

Write $X=P\setminus Q$, $Y=Q\setminus P$, $Z=P\cap Q$. All sizes required by a support are positive. Probabilities of rows include the loop. Put $L=\log_2 n$.

**Case 1.** Choose $Z$ of size $k$ and two points $u,v$ of $X$ with respective hits 1 and 3. All rows of $Z$ miss $Z,u,v$, and $u$ misses $Z$. Any other row missing $Z$ and hitting $u$ or $v$ must belong to $X$, so receives no arrow from $Z$. With $q=2^{-k}$, $\lambda=nq$, the first moment is bounded by

$$
\binom nk n^2 2^{-k^2}q^3
(1-\tfrac34 q(1-q))^{n-k-2}
\le C 2^{-k}\lambda^{k+2}e^{-3(1-q)\lambda/4}/k! .
$$

The incoming and outgoing tests for each remaining point use separate bits. The right side is at most $C'(k+2)^2 (2/3)^k$ by the Poisson point-mass bound and boundedness of $(1-q)^{-k-2}$. Each fixed term vanishes, so the sum does too.

**Cases 4, 7, 10.** In order take $(D,F)=(X,Y),(Z,Y),(Z,X)$. Both sets are independent, $F$ misses $D$, all of $D$ hits $F$, and all other rows hit $D$. In particular the rows missing $D$ are exactly $D\cup F$. Put $s=|D|+|F|$, $b=|F|$, and write $B(N,p;j)$ for a binomial point probability. The expected number of ordered pairs at these sizes is exactly

$$
 B(n,2^{-(s-b)};s)\ B(s,2^{-b};b).
$$

Indeed first choose the $s$ rows, then choose the $b$ of them missing $F$. The two columns of tests use disjoint destination sets. For $s>4L$ either $b>s/2$ or $s-b\ge s/2$. The corresponding second or first mass has a summably small tail by $B(N,p;j)\le(eNp/j)^j$. For $s\le4L$ and $b>4\log_2 L$ the second mass is negligible even summed over $O(L^2)$ pairs. For the remaining pairs the first mean $\lambda=n2^{-(s-b)}$ must lie between $s/2$ and $2s$. Outside this range binomial tails are exponentially small in $L$, since either $s\ge L/2$ or $\lambda\ge\sqrt n$. Inside it $s=L+O(\log L)$, and for each $b$ only a bounded number of $s$ qualify. The first mass is $O(L^{-1/2})$ by Stirling. The sum tends to zero.

## 3. Counting rows that miss the first set

The following notation also underlies the positive constructions. Partition the active vertices into $E,F,J$ with sizes $a,b,c$. Write $T=E\cup F$ and $s=a+b$. The roles are

* $T$ is exactly the set of rows missing $P$.
* $J$ is exactly the set hitting $P$ but missing $Q$.
* All remaining rows hit both sets.

In every case $P=E\cup J$. Let $w=2^{-(a+c)}$ and let $v$ be the probability a row hits $P$ but misses $Q$. In the two regimes needed here

| Regime | $(E,F,J)$ | $Q$ | $v/w$ |
|---|---|---|---|
| B | $(X,Y,Z)$ | $F\cup J$ | $(2^a-1)2^{-b}$ |
| C | $(Z,Y,X)$ | $F\cup E$ | $(2^c-1)2^{-b}$ |

Let $M_n(s,c)$ denote the multinomial mass for counts $(s,c,n-s-c)$ with probabilities $(w,v,1-w-v)$ at these sizes. For a specified partition, the bits from $T$ into $F$ are fresh after imposing the three roles since $T$ only tests $P$. Thus the expected number of such partitions, with an additional requirement on these bits of probability $H$, is

$$
 M_n(s,c)\binom{s}{b}H . \tag{1}
$$

The multinomial coefficient chooses the sets of rows in the three roles, and the remaining factor splits the first set. The fact that the probabilities depend on the chosen sizes causes no problem in this count.

We use two elementary bounds. Summing $B(n,p_j;j)$ with $p_j$ halving at each step over $j\ge r\ge1$ costs $O(r^{-1/2})$. Only a bounded number have $np_j\in[j/2,2j]$, and the rest cost $O(e^{-\kappa r})$ by binomial tails. Here $p_j\le1/2$ in applications. For fixed $j$ the sum tends to zero if $np_j\to\infty$, so in that setting the full sum tends to zero by truncation. Also, summing $B(n,p;s)$ for **fixed** $s\ge1$ over a sequence of probabilities halving from any starting value $\le1/2$ costs $O(1)$ uniformly. Terms with $|np-s|>s^{2/3}$ cost $O(e^{-\kappa s^{1/3}})$ in total for large $s$. In fact the comparable means give only boundedly many terms, large means give a geometric tail of exponential bounds, and below $s/4$ one can sum $(enp/s)^s$. Constants $\kappa>0$ may change.

### 3.1. Regime B

**Cases 11–13.** $E$ misses $F$, so $H\le 2^{-ab}$. Sum first over $c$, bounding $M_n$ by the marginal $B(n,v;c)$. The mean halves as $c$ increases, so for fixed $a,b$ this sum is bounded and tends to zero. The remaining factor is summable over $a,b\ge1$. Indeed with $d=\min(a,b)$ it is bounded by $(s2^{-s/2})^d$.

**Case 16.** $F$ misses itself, so $H\le 2^{-b^2}$. For $b\ge s/4$ the same argument applies. For $b<s/4$, $\binom{s}b 2^{-b^2}\le2^{O((\log s)^2)}$. But $v/w\ge2^{s/2-1}$. The sum over $c\ge 2^{s/4}$ of the second marginal is $O(2^{-s/8})$. For smaller $c$, either $nw<2^{-s/8}$, making the first marginal at most $(e2^{-s/8}/s)^s$, or $nv\ge 2^{3s/8-1}$, giving a doubly exponentially small lower tail in $s$ for the second marginal. This supplies a summable bound. For fixed $a,b$ the preceding marginal argument still gives convergence to zero.

### 3.2. Regime C

For this paragraph set $t=b+a$ as before, but remember that **$E=Z$ and $J=X$**. Thus when $a,b$ are fixed the free summation variable $c$ is the number of $X$ points. Here $w=2^{-(a+c)}$ halves with $c$, whereas $v=2^{-t}(1-2^{-c})$ increases.

**Cases 22 and 25.** $E$ misses $F$. Use $H\le2^{-ab}$ and the bounded sum of the first marginal at fixed $t$ over $c$. For fixed $a,b$ this sum with both roles imposed tends to zero. When $c<\sqrt n$, $nv\ge n2^{-t-1}$ makes the second marginal exponentially small. Above that cutoff the first marginal has a geometric tail. Summability follows as in cases 11–13.

**Cases 20 and 21.** $F$ misses itself. Write $G=\binom{t}b 2^{-b^2}$. For $b>3\log_2 t$, $G\le t^{-2b}$ and the preceding fixed-size convergence applies. For $b\le3\log_2 t$ we have $G\le 2^{O((\log t)^2)}$. The contribution outside $|\lambda-t|\le t^{2/3}$, where $\lambda=nw$, is summably bounded by the fixed-count estimate and tends to zero. It remains to sum the central terms for growing $t$.

For each $t,b$ there is at most one central $c$ for large $t$. For $c>6\log_2 t$ the second mean $nv=\lambda(2^c-1)2^{-b}$ is at least a constant times $2^{c/2}$, so this range is negligible by a lower tail. Otherwise $t=L+O(\log L)$ and $n$ grows exponentially in $t$. Given the first count $t$, the second has distribution $\mathrm{Bin}(n-t,v/(1-w))$. Uniformly in this range its mass at $c$ is at most $(1+o(1)) e^{-z}z^c/c!$ with $z=nv$, by expansion of the binomial probability since $z$ is polynomial in $t$. Also $G\le (1+o(1))(\lambda2^{-b})^b/b!$. Multiplication and the Poisson mass bound at $b+c$ give the upper bound

$$
(1+o(1))\binom{b+c}{b}(2^c-1)^{-b}.
$$

This is $O(b+1)$ for $c=1$ and bounded for $c\ge2$, since $\binom{b+c}b\le(c+1)^b$. The first mass is $O(t^{-1/2})$. There are $O((\log L)^2)$ central pairs $t,b$ left, so their total tends to zero.

## 4. Seven recurrent tables from smaller constructions

### A bounded second layer (cases 2, 3, 6, 8)

Take $n=k2^k$ and look for an independent $k$-set $D$ with exactly $t$ outside rows missing it, forming $F$. Use $t=1$ for cases 2 and 6 and $t=2$ for 3 and 8. Put $P=D$ and take $Q=F$ for 2 and 3, $Q=D\cup F$ for 6 and 8.

Write $q=2^{-k}$, $I=\binom nk 2^{-k^2}$. The mean count before testing the square of $F$ is
$I B(n-k,q;t)\sim k^{t-1/2}/(t!\sqrt{2\pi})$.
The normalized second moment tends to one. Disjoint choices of $D$ use disjoint columns. At overlap $1\le j<k$ the bound on the normalized contribution is

$$
 p_j 2^{j^2}\,C_t\exp(k2^{j-k}+o(1)),
$$

where $p_j$ is the probability two uniform $k$-sets overlap in $j$ vertices. Indeed outside the union at most $2t$ rows may miss at least one of the sets. Their count is binomial with success probability $2q-q^2 2^j$. The polynomial factor in its lower tail is $O_t(k^{2t})$, cancelled by the squared individual mass. The sums vanish by the two geometric estimates of [the independent-union proof, Section 4](INDEPENDENT_TESTS.md#4-counting-the-unique-omission), since $\ln I=k+o(k)$. The diagonal is the reciprocal mean.

Condition on one candidate and the identity of $F$. Prescribe the empty square on $F$ for $t=1$, and only the loop at its last vertex for $t=2$. This costs a fixed positive factor. Split $D$ by the exact bits towards $F$. All $2^t$ pieces have size $(2^{-t}+o(1))k$ with high conditional probability. Outside $D\cup F$ use each nonempty hit pattern on these pieces and each bit pattern on $F$. Conditional on hitting $D$, each such class has mean at least $2^{\Omega(k)}$, since some linear piece is hit. The classifications use only columns of $D\cup F$. Thus all exterior classes are huge and every row hits them all with high probability. The resulting fixed image realizes exactly the stated support. If $Y$ counts candidates and $Z'$ completed ones, $\mathbb E Z'\ge c_0\mathbb E Y$ and $\mathbb E (Z')^2\le\mathbb E Y^2$. Cauchy–Schwarz gives a positive lower bound for existence. This same argument will be used again below.

### Reusing marked-kernel images (cases 5, 9, 28)

Use the [marked-kernel note](MARKED_KERNEL_IMAGES.md), with its edge orientation from the mark to an outside row. In that note's notation take our $P$ to be its unmarked independent point and $Q$ to consist of its mark and $C_0,C_1$. The twelve-point image gives case 5 and the ten-point image gives 28. For case 9 use the ten-point image and add $P$ to $Q$. The audit reads the target adjacency rules directly. Recurrence here uses the hand estimates for these images in that note.

## 5. A common count for the last ten positive cases

Use $E,F,J,T,a,b,c,s,w,v$ as in Section 3 and add regime D, where $Q=F$ and $v=2^{-b}(1-w)$. In every regime prescribe **exactly** $e$ members of $E$ and $f$ members of $F$ which miss $F$. These marks have hit mask 0. All unmarked members of $T$ have hit mask 2, $J$ has hit mask 1, and all outside vertices have hit mask 3. The marks are singletons when present. The parameters below are deterministic. Put $d=\lceil\log_2 k\rceil$.

| Regime | $n$ | $(a,b,c)$ | $(e,f)=(1,1)$ | $(1,0)$ | $(0,1)$ |
|---|---|---|---:|---:|---:|
| D | $2k2^k$ | $(k-1,k+d,1)$ | 14 | 15 | 27 |
| D | $2k2^k$ | $(k,k+d,0)$ | 17 | — | — |
| B | $2k2^{3k}$ | $(k,k,2k)$ | 18 | 19 | 29 |
| C | $2k2^{2k-1}$ | $(k,k,k-1)$ | 23 | 24 | 26 |

In regime D the membership of both $E$ and $J$ is 1. In B the memberships of $E,F,J$ are $1,2,3$ and in C they are $3,2,1$. These facts determine the codes without any appeal to the original formula.

Let $Y$ count the prescribed ordered partitions, including the indicated choice of marked vertices. With $m=e+f$, (1) gives

$$
 \mu=\mathbb E Y=M_n(s,c)\binom{s}{b}
 a^e b^f 2^{-mb}(1-2^{-b})^{s-m}. \tag{2}
$$

In B and C the two means $nw,nv$ differ from $s,c$ by $O(1)$ and $M_n(s,c)=\Theta(k^{-1})$. Thus $\mu=\Theta(2^{(2-m)k}k^{m-3/2})$. In D the first mean is $2k$ and $s=2k+O(\log k)$, while $nv$ stays between positive constants and $c=0$ or 1. Hence $M_n(s,c)=\Theta(k^{-1/2})$. Here $\binom{s}{b}=\Theta(2^{2k+d}/\sqrt{k})$ and $2^d=\Theta(k)$, giving $\mu=\Theta(2^{(2-m)k})$. These mass estimates follow by Stirling, or by factoring into two conditional binomial masses. In particular the mean is bounded below even when it does not diverge.

## 6. Overlaps for the ten counts

We show $\mathbb E Y^2=O(\mu^2)$. A candidate is a specified partition with marks. Its active set $S=E\cup F\cup J$ has size $O(k)$. All entries read are in columns of $S$. Write $\ell=k,3k,2k$ respectively in D, B, C, so $n=\Theta(k2^\ell)$ and both $|P|,|Q|$ are $\ell+O(\log k)$. The basic required zeros are

$$
 T\times P,\qquad J\times Q,\qquad
 \{\text{marks}\}\times F . \tag{3}
$$

Given these zeros, the additional hits within $S$ have joint probability $1-o(1)$, since each is towards an allowed group of linear size. For exterior rows both hits are required. The chance of failing either is $O(2^{-\ell})$ per row. Candidates related just by a permutation have equal probability.

### General overlap bound

For two independent uniform candidates, let $h=|S\cap S'|$ and $b_*$ count common ordered zero entries of (3). The fraction of pairs with this overlap is at most $(Ck^2/n)^h$ for $h>0$. The ratio of joint success probability to the product is at most

$$
 C\,2^{b_*}\exp\!\left(C n\min(2^{-\ell},2^{-2\ell+h})\right). \tag{4}
$$

Indeed drop the hit conditions within the union. This loses a bounded factor from the internal hits and $1+o(1)$ from the $O(k)$ exterior rows removed per candidate. On each remaining row joint failure requires missing a column set from each candidate, with at most $h$ common columns. Sum over the four choices, or simply bound by the individual failure probability. Divide the joint hit probability by the product of the individual ones and multiply over independent rows. This gives (4). Disjoint candidates are independent. For $1\le h\le\ell/2$, $b_*\le h^2$ gives a vanishing geometric sum.

### D. A nearly common first column set

In D write $j=|P\cap P'|$, $r=k-j$. Apart from at most $2(c+m)$ exceptional rows of the two candidates all shared forced zeros have columns in $P\cap P'$. Thus $b_*\le h(j+6)$. For $h>k/2$ and $r\ge 10\log_2 k$ the overlap fraction times (4) is summably small, since the exponential correction is at most $\exp(O(k))$ and the leading power is bounded by $(C' k2^{-r})^h$.

For $r<10\log_2 k$ condition on **one successful candidate**. Given $P'$, its rows missing $P'$ determine $E'=P'\cap T'$ and $F'=T'\setminus P'$. The remainder of $P'$ is $J'$ and the marks are determined by the hits on $F'$. Thus for $r=0$ only the identical candidate can occur.

For $r>0$ let $u$ of the $r$ additions to $P'$ come from outside $S$. There are at most $n^u k^{O(r+1)}$ choices, including a guess of $J'$ when it is a singleton. At least $k-r-4$ unchanged members of $E$ are unmarked in the first candidate and must miss $P'$. They previously had to hit $F$. Their new $r$ zeros per row cost at most $2^{-r}/(1-2^{-b})$ in conditional probability per row. Every newly added exterior vertex in $E'$ must miss $P'$, costing at most $2^{-k}/(1-O(2^{-k}))$ per row.

If a newly added exterior vertex belongs to $J'$, it instead must miss $F'$. Reveal the rows **outside $P'$** towards $P'$ first. They determine $F'$ and we can discard the choice if its size is wrong. The row of this new vertex is independent of that exposure, under the original rowwise conditioning. Missing $F'$ costs at most $2^{-b}/(1-O(2^{-k}))$. Thus all $u$ additions from outside pay at least $k$ bits each up to bounded factors. All estimates concern distinct rows and we have not paid for conditions on the revealed rows. Summing, the conditional expected number of distinct close successes is at most

$$
 \sum_{1\le r<10\log_2 k}\sum_{u=0}^r
 k^{O(r+1)}(n2^{-k})^u 2^{-r(k-r-4)}=o(1).
$$

Including the identical candidate contributes at most $(1+o(1))\mu$ to the second moment. This proves the bound in D.

### B and C. A dense overlap must preserve the groups

Ignore the at most two marked rows for leading terms. The graph of forbidden rectangles on the three groups has arrows
$$
 E,F\longrightarrow E,J,\qquad
 J\longrightarrow
 \begin{cases} F,J &\text{in B},\\ E,F &\text{in C}.\end{cases}
$$
Each source group forbids columns of total size $\ell+O(1)$. This graph is strongly connected, its rows together with columns distinguish all three groups, and it has no nonidentity automorphism. For the last fact, $E,F$ are the only pair of equal rows and their loops differ.

Use the $3\times3$ matrix of intersections of groups of the two candidates, divided by $k$. Its possible limits have row and column sums at most the group weights $(1,1,2)$ or $(1,1,1)$ respectively. With $h>\ell/2$, outside any fixed neighbourhood of the full diagonal matrix of weights there is a uniform gap
$$
 b_*\le \ell h-\eta k^2
$$
for some $\eta>0$ and all large $k$. Here are details. The normalized shared zero count is a quadratic function of the normalized intersections up to $O(1/k)$ from the marks. At equality in the limit, every source type represented with positive overlap must have every bit of its forbidden destination groups in the overlap in the first candidate. Hence those destination groups have full row sums. Strong connectivity propagates fullness to every group, and likewise the column sums are full. The two zero patterns must now agree on every pair of positive intersection cells, since their total sizes agree and their intersection has full size. If one row of the intersection matrix met two columns, the corresponding types of the second candidate would have identical incoming and outgoing patterns, using fullness to test against each type. This cannot happen. The resulting permutation must preserve the graph, hence is the identity. Compactness proves the gap. Combining it with (4) and the overlap fraction gives a vanishing sum since the remaining exponential costs are at most $2^{O(k\log k)}$.

Near the full diagonal condition again on one successful candidate. Let $u$ be the number of new active vertices, and $r=|P'\setminus P|+|Q'\setminus Q|$. The two memberships distinguish all three groups and the exterior. At most $2r$ vertices change group, because the two column sizes are fixed. If $r=0$, the marks are determined and the candidate is identical. For $r>0$ there are at most $n^u k^{O(r+1)}$ choices with given $r,u$, including marks. Take the neighbourhood small enough that each of $T\cap T'$ and $J\cap J'$ contains at least $k/2$ old unmarked rows. These rows must respectively miss the additions to $P$ and to $Q$. Within each row the added bits were previously free except for a hit condition of probability $1-2^{-\Omega(k)}$. Thus together they cost at most $(1+o(1))2^{-kr/2}$. Each new active vertex was exterior and must now miss at least $\ell-O(1)$ columns, at cost $O(2^{-\ell})$ per row. The rows are independent given the first candidate. Since $u\le 2r$ and $n2^{-\ell}=O(k)$, the conditional sum for $r>0$ vanishes. This completes the second moment proof.

## 7. Completing a successful partition to a bounded image

The count alone does not give a finite counterframe. We now prove that, conditional on **a specified successful candidate**, the probability of a bounded image preserving both memberships is bounded below independently of $k$. In fact a fixed choice of signs for the fluctuations below specifies the whole finite target.

### 7.1. Splitting the active groups

Keep each mark as a singleton, and also $J$ when it has size one. Split each nonsingleton remainder by its arrow to a permitted singleton, if there is one. In detail, the unmarked parts of $E,F$ split according to their bit to the mark of $F$ when $f=1$. In B, $J$ splits according to its bit to the mark of $E$ when $e=1$. In C, $J$ misses $Q$ and has no such bit. In D, $J$ when present is itself a singleton. Prescribe that this single row hits every permitted singleton including itself. That costs at most a fixed number of bits.

For the internal rows we may first impose only the forced zeros, since the required positive hits then fail with probability $o(1)$ in total. The splitting bits in nonsingleton groups are independent fair bits. Each large piece has size of the form

$$
 \alpha k+\beta\log_2 k+\Delta\sqrt{k}+O(1)
$$

where the leading weights $\alpha$ are the group weights or their halves, and the logarithmic term only concerns $F$ in D. Unsplit groups have zero deviation. Split a group in two with opposite deviations, taking the hit side positive. Require the positive deviations for $E,F,J$ to lie in intervals of radius $1/20$ around $1,2,4$ respectively when split. Each such event has probability bounded below by the binomial central limit theorem, independently across groups. For any collection taking just one piece of at least one split group, the sum of deviations is bounded away from zero. This follows from the largest of $1,2,4$ exceeding the sum of the smaller ones. Rounding of group sizes changes the endpoints by $O(1/\sqrt k)$.

With high probability every active row hits every permitted large piece. Indeed these remaining bits towards large pieces are fresh given the splits and zeros. There are $O(k)$ rows and each such piece has linear size. Conditioning back on internal hit requirements preserves the positive lower bound. These steps do not use the exterior rows.

### 7.2. Exterior signatures at the first size threshold

A row outside $S$ is classified by all its bits towards singletons and its exact hit pattern on the large pieces. Keep only signatures giving hits on both $P,Q$. For such a signature let $W$ be the collection of missed large pieces and let $l$ be the number of singletons. Its conditional probability is

$$
 \frac{2^{-l}}{1-w-v}\ 2^{-\sum_{A\in W}|A|}
 \prod_{A\notin W}(1-2^{-|A|}),
$$

with the product over large pieces. The trials are independent across exterior rows. Put $g=\ell/k$ and let the missed weight be the sum of the leading weights of the missed pieces.

* Below $g$ the mean is exponentially large. Above $g$ it vanishes.
* At $g$ with a partially missed split group, the deviation has a fixed sign bounded away from zero. The mean tends to zero or exceeds every fixed power of $k$ according as the sign is positive or negative.
* In the remaining equality cases the miss list contains only whole nonsingleton remainders. The following table gives every possibility before testing the two required hits.

| Regime | Whole remainders missed | Mean order if permitted |
|---|---|---|
| D | $E$ | $k$ |
| D | $F$ | bounded |
| B | $E,J$ or $F,J$ | $k$ |
| C | any two of $E,F,J$ | $k$ |

For example the missed remainder of $F$ in D has size $k+\lceil\log_2 k\rceil-f$, giving bounded mean. Each order-$k$ cell has mean $\gamma k+o(1)$ for a fixed $\gamma>0$. To compute it, if the missed column count is $gk-d_0$, then $\gamma=2^{d_0-l} n/(k2^{gk})$. The constant factor $n/(k2^{gk})$ is 2 in D and B and 1 in C.

Require all bounded-mean and vanishing-mean cells to be empty. For each order-$k$ cell require its size in $[\gamma k+16\sqrt{k},\gamma k+17\sqrt{k}]$. These joint requirements have probability bounded below. Indeed the union of this finite collection has row probability $O(k/n)$. For any allowed vector of counts of total $r=O(k)$ on the collection, the multinomial mass divided by the product of Poisson masses with the same means is $1+o(1)$ uniformly. For $N=n-|S|$ trials and total probability $p_*$ the ratio is
$$
 \frac{(N)_r}{N^r}(1-p_*)^{N-r}e^{Np_*},
$$
where $(N)_r$ is a falling factorial. Its logarithm is $O(r^2/N+rp_*+Np_*^2)=o(1)$. Each growing Poisson mass summed over its indicated interval has a strictly positive limiting probability, for example by Stirling. There is no assertion that the lower bound is numerically large.

### 7.3. The second threshold and the quotient

Keep each of those order-$k$ cells as a separate class. Call them additional classes. Condition on their identities and absence of the small cells. Remaining exterior rows are independent for the preceding signature tests, conditioned to belong to the remaining signatures. Columns of the additional classes have never been tested. Refine each remaining signature by which additional classes it misses.

The new mean has the same threshold test after adding the weights $\gamma$ of missed additional classes, since their miss probabilities multiply and each required hit has probability $1-o(1)$. At equality with any such additional miss, the total deviation is positive, since $16>1+2+4+3/20$. Equality without such a miss was already settled in Section 7.2. Thus each final class is absent or has size at least $k^3$ with high conditional probability, by Markov's inequality or binomial concentration. The list of surviving classes is fixed. There is at least the signature hitting everything.

Every active row and every row of an additional class hits all the additional classes with high probability, by fresh columns and their linear sizes. Exposures so far have only used columns of active and additional vertices. Thus all rows hit all surviving final classes except with probability $O(n2^{-k^3})$. Every source class now has a fixed set of successor classes. In particular the statement holds vertex by vertex, which gives a surjective bounded morphism. Give each active class its membership pair and all exterior classes membership zero. The support is the required one.

The choices in this proof are implemented in `active_target`. For example the prescribed choices give 36 points for case 17, 748 for case 18 and 284 for case 23. No minimality is claimed. From Sections 5–6 and the conditional completion bound, Cauchy–Schwarz as in Section 4 proves positive image limsup for each fixed target. No distributional assumption about a witness selected after seeing the random graph is needed.

## 8. A one-letter example without a limiting probability

Take $P=p$ and use $Q=\neg p\land\neg\Diamond p$ as a formula abbreviation. At a point write down the four bits $P,Q,\Diamond P,\Diamond Q$. For a row $(m,h)$ let $\chi_{m,h}$ be the conjunction specifying its four bits by positive or negative literals. Put
$$
 \mathcal R=\{(0,3),(1,0),(1,2),(2,0),(2,2)\},\qquad
 a_*=\neg\left(
 U\bigvee_{r\in\mathcal R}\chi_r\ \land\
 \bigwedge_{r\in\mathcal R}\neg U\neg\chi_r\right).
$$

Only $p$ and $Q$ occur as local diamond operands. Failure is exactly case 17. Indeed on this support membership in $Q$ is forced by the definition above. The preceding construction gives a positive failure limsup along $n=2k2^k$.

Here is a first-moment check of zero liminf. For arbitrary sizes $a=|P|$, $b=|Q|$, $s=a+b$, we have $T=P\cup Q$, $J=\varnothing$. At least one point in each of $P,Q$ must miss $Q$. Outside $T$ all rows must hit both. Thus the expected count is at most
$$
 B(n,2^{-a};s)\binom{s}{a}\,ab\,2^{-2b}(1-2^{-b})^{n-s}. \tag{5}
$$
The outside factor uses independence of the two column sets. Take $n=3k2^k$ and $L=\log_2 n$.

* If $s>6L$ and $a<s/3$, the factor $\binom{s}a2^{-2b}\le2^{a-b}$ is at most $2^{-s/3}$. Otherwise $n2^{-a}\le 1/n$ and the binomial upper tail absorbs even $s^2 2^s$. The sums vanish.
* For $s\le6L$ the ranges $b<L-3\log_2 L$ and $a<L-3\log_2 L$ are negligible by the outside factor and the binomial lower tail respectively, at cost $\exp(-\Omega(L^3))$. For $a>L+3\log_2 L$ with $b$ in the retained range, the first mean is below $L^{-3}$ while $s\ge L/2$, so the binomial tail again absorbs all other factors.
* We have $a=L+O(\log L)$ left. Terms with $b>1.1L$ vanish in total by $s^2 2^{a-b}$. Otherwise $s$ lies between $2L-O(\log L)$ and $2.1L+O(\log L)$, and the multiplicative factor outside the binomial mass in (5) is at most polynomial in $L$. The mean $n2^{-a}$ is either at least $3k$ or at most $1.5k$. Since $L=k+O(\log k)$ the mass is exponentially small in $k$.

Summing proves the zero subsequence. Thus the zero-one law for [one distinct test](ALMOST_SURE_FMP.md) changes already at two, even with only one letter. The argument proves positive limsup here, without claiming it equals one.

## 9. A uniform size bound

The [catalogue generator](../experiments/two_test_decision.py) constructs one specific finite image for every recurrent support. The large templates have order at most 748 by the finite enumeration of signatures, with the largest occurring for case 18. There are four finite-layer targets of order at most 66, three reused marked-kernel assignments on frames of order at most 12, and the ten earlier marked assignments have at most eight points. For the other two positive classes of the earlier sieve the following details give the smaller bounds.

* Each table has $r\le8$ rows by the functional dependency. For the 171 profile cases start from one point per row, with all edges allowed by the hit masks. Use the simultaneous assignment of [Section 2 of the independent-union note](INDEPENDENT_TESTS.md#2-exact-simultaneous-copying-on-profile-frames). For each outgoing old subset use the same default label on every unreserved new point with that subset. Merge those unreserved points, keeping every reserved seed and every old point separate. This is a further bounded-morphic image: merged points agree on their entire successor sets. Each old point sees each merged class because the point with full incoming mask was never reserved. There are at most $2r+2^r\le272$ points. The labels still realize the table.
* For the 39 strict cases apply [the strict inequalities](TWO_TEST_TABLES.md#2-a-sufficient-condition-by-strict-inequalities) using the selected tenths and adding $10^{-6}$ to every weight, including those initially zero. The code checks every internal inequality and each surviving exterior signature using integers. One point per type and one per surviving exterior signature gives at most $r+2^r\le264$ points.

The upper bound concerns finite frames validating the **full** almost sure logic. It is independent of formula length. It uses the hand recurrence arguments as well as the finite enumeration.

## 10. Reproduction and decision procedure

Run `python experiments/verify_two_test_tables.py --replay` with Lean 4.36.0 and Python 3.11+. The runner checks 437 Lean theorem declarations in 36 modules, including earlier dependencies, then runs both finite audits. The first audit prints the intermediate list of 29. The second constructs the final partition, checks 81 row distributions by exhaustive enumeration and tests a formula defining each of those 29 supports. A separate evaluator interprets the defining formulas on all 237 exported frames using the serialized edge masks.

The procedure `countertable` accepts `p` and arrays with operators `not`, `and`, `dia` and `U`. For example run

```sh
python experiments/two_test_decision.py '["dia",["not",["and","p",["not","p"]]]]'
```

For each recurrent support try both polarities of the first membership as the letter. Evaluate Booleans and $U$ directly on the rows. Evaluate a diamond only when its argument set on the support is a membership column, empty or full. Skip that trial if a needed hit is unavailable. Every successful evaluation is sound on a serial frame realizing the support. Section 1 guarantees at least one evaluable trial for any failure of positive limsup. A reported support is a certificate relative to the classification, not itself an adjacency matrix.

To export all frames, run `python experiments/two_test_decision.py --catalogue`. The JSON object is keyed by support code. The membership list uses masks 0 through 3. In each hexadecimal successor mask bit $j$ (least significant bit first) denotes an edge to point $j$, numbering from zero. With positive polarity assign $p$ to the points with odd membership masks. With negative polarity use their complement.

The finite checks can detect indexing and construction errors. The table principle, particularly the uniform overlap bounds and the two-stage refinement, requires independent mathematical review. The [many-letter follow-up](COLOUR_CAPACITY.md) gives a partial extension to multiple letters. The unrestricted question remains unresolved here.
