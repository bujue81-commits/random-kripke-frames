# Disjoint tests, silent rows and finite counterframes

**Research draft for independent review.** The unrestricted FMP is open here. The reductions to disjoint predicates and to one finite colouring are unconditional Lean results. The two-test application uses the probability estimates below and in the preceding notes. These are hand proofs. The finite audit checks their application and the boundary counts.

## 1. A smaller form of the general problem

We use the [fair directed model](ALMOST_SURE_FMP.md) with every ordered pair, including each loop, an independent fair bit. A positive image is a fixed nonempty finite frame $D$ with $\limsup_n\Pr(G_n\twoheadrightarrow D)>0$ for surjective bounded morphisms. Such a frame validates the whole almost sure logic even with the universal box $U$.

**Theorem.** In either language, FMP of the almost sure logic is equivalent to the following assertion. Fix any finite palette. With probability tending to one, **for every colouring** of the sample there is a colouring of a positive image such that every pair
$$
   (\text{own colour},\ \text{set of colours of successors})
$$
on the image occurs on the sample. Colours can disappear. No multiplicity has to be retained.

Indeed the forward direction follows by applying the [capacity equivalence](DEPTH_THREE_REDUCTION.md) to the partition into colour classes, using a single auxiliary colour. Conversely encode the whole membership vector of a valuation as one colour. A hit on any predicate is a hit on the union of the corresponding colours. Thus the conclusion gives the nonempty subset of rows needed in the earlier reduction. In particular one may equivalently require the full capacity principle for all finite numbers of pairwise disjoint predicates, now allowing points in none of the predicates.

See [PaletteReduction](../RandomKripke/PaletteReduction.lean), `fmp_iff_palette` and `fmp_iff_exclusive`. Neither result assumes the colour recovery estimate. Neither bounds the size of the palette.

### Two disjoint tests

Use two arbitrary operands $p,q$, with only these two operands allowed under local diamonds, including within $p,q$. Expand ordinary boxes by duality first. There is no restriction on the number of letters or universal boxes. The following is a proposed decidable fragment with finite counterframes validating the entire almost sure logic:
$$
    U\neg(p\land q)\ \longrightarrow\ a .
$$
This includes syntactically disjoint operands such as $p$ and $\neg p$ when the guard is automatic. The Lean result `disjoint_pair_fmp` takes the coloured transfer property for two exclusive predicates as a premise. The application of the hand proofs to this premise is in Section 6. Localizing the full guarded formula gives the corresponding basic instance on two-step frames.

### Notation and new counts

Write $X=P\setminus Q$, $Y=Q\setminus P$, $Z=P\cap Q$, $O$ for the exterior. Membership and hit masks use bits $1,2$. Thus $X_1$ is the row with membership 1 and hit 1. A code lists hit masks for $O,X,Y,Z$ in that order. A dash means no such points. An exact support must realize every listed row and no others. Fixed positive demands specify lower bounds on the number of distinct points needed in a finite image. A **silent** point has hit 0, including when its own membership is zero.

The [last checkpoint](COLOUR_RECOVERY.md) left 146 exact supports up to exchange. These results apply on that list.

| Argument | Conclusions | Supports up to exchange |
|---|---|---:|
| Section 2 | Negligible | 32 |
| Section 3 | Free, or a shared capacity of two | 3 + 37 |
| Section 4 | Free | 27 |
| Section 5 | Negligible or free | 3 + 1 |
| [Remaining](../experiments/results/two_test_after_palette.txt) | Unresolved | 43 |

Free means the exact support with every fixed demand list occurs on a positive image. Negligible means its realization probability tends to zero. All new criteria allow exchanging the two predicates.

## 2. Why at most two silent points survive

Suppose $X,Y$ are both nonempty. Exterior hits are among $0,3$. Every point in $X\cup Y$ misses at least one predicate, and all of $Z$ is silent. In this section no point in $P\cup Q$ sees both predicates.

**Claim.** With high probability no such valuation has three or more silent points, simultaneously over all choices. Moreover unless $X$ and $Y$ share an allowed nonzero hit mask, the exact support is negligible.

Put $x=|X|$, $y=|Y|$, $z=|Z|$, $c=|O_0|$, $m=x+y$, $r=z+c$, $s=m+r$. The $s$ points are exactly those missing at least one predicate. For fixed sets, each row has this property with probability
$$
 w=2^{-x-z}+2^{-y-z}-2^{-x-y-z}.
$$
Conditional on it, the probability of silence is $\gamma=1/(2^x+2^y-1)$. The expected number of placements with at least three silent points is at most
$$
 B(n,w;s)\binom{m+r}{r}\binom{r}{z}\binom{m}{x}
     \gamma^r\binom{m}{u}\gamma^u,\qquad u=\max(0,3-r),
$$
where $B(n,w;s)$ is the binomial point mass. This follows by selecting the $s$ points, partitioning them, and designating $u$ extra silent points. In particular silent exterior points must be paid for as well.

For fixed sizes the binomial mass tends to zero. Dropping it gives a summable bound. To see this, let $M=\max(x,y)$, so $\gamma\le2^{-M}$, $m\le2M$ and $2\gamma\le2/3$. Summing over $z$ gives $2^r$. For $r=0,1,2$ the bound is $O((m+1)^3 2^m\gamma^3)$. For $r\ge3$ the same bound holds after summation. Indeed the ratio of successive terms $\binom{m+r}{r}(2\gamma)^r$ is at most $2\gamma(m+4)/4$ for $r\ge3$, eventually less than $1/2$, and the finitely many small $M$ have convergent series. Summing over $x,y$ now costs only a polynomial times $2^{-M}$. This proves the simultaneous claim.

If no nonzero hit is shared, each nonzero hit mask determines the membership. With at most two silent points the ambiguity is bounded, contrary to [the quantitative recovery estimate](COLOUR_RECOVERY.md#1-statement) for nonconstant colourings. Here each point is coloured by its membership and the set of successor colours determines the hit mask by taking the union. Alternatively, for a direct proof, fix $x,y,z,c$ with $z+c\le2$. After selecting the $s$ points, sum over all assignments of conditional hit masks to them. The distribution depends only on the sizes, and given the hits, there are at most $4^2$ assignments of memberships when at most two points are silent. With at least one silence the resulting bound is $16 B(n,w;s)s\gamma$, summable after dropping the binomial factor. With no silence use [qualitative recovery](COLOUR_RECOVERY.md). In the 32 new exclusions there is always a required silence.

## 3. A common nonzero hit is sufficient

Under the hypotheses of Section 2 assume $O_3$ is present and $X,Y$ share hit 1, possibly after interchange. All other allowed rows may be specified independently. Then **every fixed demand list with total silent demand at most two can be met on a positive image**. Section 2 proves the converse outside a negligible event. To see why the converse also constrains a fixed positive image, pull a valuation back through the surjective bounded morphism. All hit masks and nonempty fibres are retained.

### The mean

Let $z,c,e,f$ be the demands for $Z_0,O_0,X_0,Y_0$, respectively, taking zero for absent rows. Write $t=z+c+e+f\le2$. Prescribe exactly $b_X,b_Y$ points for $X_2,Y_2$, and put $b=b_X+b_Y$. The other two rows are large. Let
$$
 d=\lceil\log_2 k\rceil,\quad x=k+d,\quad y=k,\quad K=k+z,\quad
 n=2k\,2^K.
$$
Count disjoint labelled groups of the indicated sizes, with $|X|=x, |Y|=y$. Every other point is $O_3$. The points within one group are unordered. Let $S$ be the union of all groups except $O_3$. Its size is $s=x+y+z+c$. For the $w,\gamma$ of Section 2 define
$$
   a_1=(2^x-1)\gamma,\qquad a_2=(2^y-1)\gamma.
$$
The mean count is exactly
$$
 B(n,w;s)\binom{s}{x,y,z,c}
 \binom{x}{e,b_X,x-e-b_X}
 \binom{y}{f,b_Y,y-f-b_Y}
 \gamma^t a_2^b a_1^{s-t-b}.
$$
Here $nw=2k+O(1)$ and $s=2k+O(\log k)$, so the binomial mass is $\Theta(k^{-1/2})$ by Stirling. The first multinomial is $\Theta(2^{2k+d}k^{z+c-1/2})$. The other two give $\Theta(k^{e+f+b})$, $\gamma=\Theta(2^{-k-d})$, $a_2=\Theta(1/k)$ and $a_1^{s-t-b}=\Theta(1)$. Thus
$$
    \mu=\Theta(2^{(2-t)k}).
$$
At the boundary $t=2$ the mean stays bounded away from zero. We need a bounded second moment ratio there.

### Overlaps

The proof extends [the nearly common column set estimate](TWO_TEST_COMPLETION.md#6-overlaps-for-the-ten-counts). For two candidates put $h=|S\cap S'|$, $j=|Q\cap Q'|$ and $r=K-j$. Disjoint candidates use disjoint columns. At overlap $h>0$ the fraction of pairs is at most $(Ck^2/n)^h$. If $b_*$ counts shared forced zero entries, the ratio of joint probability to the product is at most
$$
 C2^{b_*}\exp\!\big(C n\min(2^{-K},2^{-2K+h})\big).
$$
Indeed ignore positive hit tests on the union. Within each candidate their conditional cost after forced zeros is $1-o(1)$ as all required hits are on linear groups. Dropping exterior tests there also costs $1+o(1)$. On each remaining row a joint failure requires missing one of $P,Q$ on each side. The four pairs of column sets have intersections of size at most $h$. Rows are independent. We have $b_*\le h^2$ and also $b_*\le h(j+2(t+b))$, since except on at most $2(t+b)$ rows the common zeros are confined to $Q\cap Q'$. The sum for $h\le k/2$ is a vanishing geometric bound. For $h>k/2$ and $r\ge10\log_2 k$ the bound $(C' k2^{-r})^h\exp(O(k))$ gives a vanishing sum.

For the remaining overlaps condition on one specified success. First take $0<r<10\log_2 k$. Guess $Q'$, the $b_Y$ members of $Y'_2$ inside it, and the $b_X$ members of $X'_2$ outside it. If $u$ additions to $Q'$ and $v$ members of $X'_2$ lie outside $S$, there are at most $n^{u+v}k^{O(r+1)}$ guesses. Reveal the rows **outside** $Q'\cup X'_2$ toward $Q'$. This determines the exterior misses of $Q'$ for a successful guess. They must form $(X'\setminus X'_2)\cup O'_0$. Reject wrong sizes and try the polynomially many choices for $O'_0$. The remaining identified subset of $X'$ has size $x-b_X$. All further choices of exceptional labels cost at most another polynomial.

At least $K-r-O(1)$ retained members of $Q$ have hit 1 in both candidates. In the unexposed rows of these points the $r$ new columns must all be missed, costing at most $2^{-r}/(1-2^{-x})$ per row conditional on the first success. Every new exterior member of $Q'$ must miss $Q'$ or, for $Y'_2$, the identified subset of $X'$. Every new exterior member of $X'_2$ must miss that subset too. These are separate unexposed rows. Each costs at most $C2^{-k}$ conditional on the original exterior hits. The total conditional contribution is bounded by
$$
  \sum_{r,u,v} k^{O(r+1)}(C n2^{-k})^{u+v}
                2^{-r(K-r-O(1))}=o(1),
$$
using $u\le r$ and bounded $v$.

For $r=0$ put $M=\{u:u\text{ misses }Q\}$. We have $S=M\cup Q\cup X_2$, and $Y_2$ is fixed by $Q\setminus M$. Retain only first candidates in which every hit-1 point has more than $c$ successors in $M\setminus Q$. This holds with conditional probability $1-o(1)$ by a binomial tail bound. In any successful candidate with the same $Q$, at most $c$ of these destinations lie outside $X'$. Consequently all $t$ silent points have to be exactly the old silent points. The allocation of their labels costs a bounded factor. The only remaining choice is $X'_2$. For $v$ new members outside $S$, each must miss a now specified set of size $x-b_X$ in $M\setminus Q$. Thus the conditional expected number is at most
$$
     C\sum_{v=0}^{b_X}(C n2^{-x})^v=O(1).
$$
This bound permits more than one success on the same $Q$. In total the retained count has second moment $O(\mu^2+\mu)$ and mean asymptotic to $\mu$.

### Completing an image

We give details because a count of colourings alone would not supply a fixed frame. In this and later constructions use [the completion argument](ROW_CONSTRUCTIONS.md#1-completion-and-the-order-of-conditioning) and the following conventions. Keep all bounded exceptional groups as individual points. Split a linear group by its outgoing bits to the individual points, whenever not prescribed, and by independent labels from a sufficiently large fixed finite set to supply demands. Every allowed piece has linear size with high probability. Positive requirements to large groups can first be ignored since their total failure probability among the active rows is $o(1)$ under just the zero prescriptions. All active hits on permitted linear pieces then occur with high probability by fresh bits. The random labels can be included in the probability space.

Here the two linear groups are the hit-1 parts of $X,Y$, of sizes $k+d-O(1)$ and $k-O(1)$. Require every exterior row to hit the first linear group. Conditional on both original hits this has probability bounded below simultaneously, since $n2^{-x}=O(1)$. Separate the exterior rows missing the second linear group as $R$. Split them by their bits to individual points. They must hit $Q$ through its exceptional points. Each possible cell, if any, has mean $\Theta(k)$, and all these rows hit all pieces of the first group with high probability.

The remaining rows are independent conditional on hitting both linear groups. Split by all hits on the current pieces, including $R$ and the individual points. Missing a whole linear group is forbidden. If no linear piece or $R$ piece is missed, only a bounded number of individual points can be missed. A nonempty proper selection within either group has binomial fluctuations of variance $\Theta(k)$, conditional on the other group. Any nonempty selection from $R$ also has binomial variance $\Theta(k)$ before its sizes are revealed, independently of the internal splits. Thus the probability of a missed total within $8\log_2 k$ of $\log_2 n$ tends to zero by the binomial maximum atom bound. The number of possible lists is fixed. Check this separation before imposing events of conditional probability $1-o(1)$.

Consequently every final signature is absent or abundant. The class hitting everything is abundant. Split for any further exterior demands. All active rows hit all $R$ pieces and every point hits every final piece with high probability by fresh columns. Mapping to the resulting classes gives equality of successor images. Conditional completion has probability bounded below for a specified candidate. By Cauchy–Schwarz the same holds for existence of a completed candidate. There are only finitely many possible targets at these fixed demands, so one has positive limsup. We will use this last step again below.

## 4. Overlapping predicates with additional prescribed points

Assume the following lists of **allowed** hits and require at least the listed compulsory ones. In each case any support between these bounds is covered subject to the extra condition below.

| Membership | Allowed | Compulsory |
|---|---|---|
| $O$ | 0,3 | 3 |
| $X$ | 0,2 | 2 |
| $Y$ | 0,1,2 | 1 |
| $Z$ | 0,1 | 1 |

If at least one of $O_0,X_0,Y_2$ occurs, the support is free. This generalizes [the earlier overlapping construction](TWO_BIT_RULES.md#5-overlapping-sets-with-one-exceptional-direction). Here $Q$ may have internal loops and some prescribed points of $Q$ must miss all of $P$.

### First selection

Denote the demands of $X_0,O_0,Y_2,Y_0,Z_0$ by $a,o,r,u,v$ respectively, using zero for absent rows. Put $t=a+o$, $b=r+u+v$. Take $n=k2^k$. Choose a $k$-set $Q$ with exactly $r$ marked loops and all other internal entries zero. Require exactly $t$ exterior rows missing $Q$, forming $F$. Label them $X_0,O_0$ by vertex order. The looped points are $Y_2$. Name $u+v$ additional points of $Q$ as $Y_0,Z_0$ by order. Call all $b$ exceptional points in $Q$ together $B_0$. Require $F\cup B_0$ to miss $F$.

The expected count is
$$
 \binom nk\binom kr 2^{-k^2}B(n-k,2^{-k};t)\,2^{-(t+b)t}
 =\Theta(k^{r+t-1/2}).
$$
It diverges since $r+t>0$. The [small exterior layer argument](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions) gives concentration. For overlap $1\le j<k$ the bound there is unchanged with fixed $t$, even $t=0$, because common prescribed entries save at most $j^2$ bits. Different loop sets on the same core are incompatible, so this contribution is just the reciprocal mean. Disjoint cores use independent columns before the finite prescriptions into $F$. The two uniform exterior layers avoid the opposite cores and one another except with probability $O(k/n)$. On this event of avoidance the additional tests are independent.

### Second selection

Condition on one specified success including $F$. Choose an integer $c\ge t+b+2$, put $\alpha=2^{-c}$ and take $k$ so $d=\alpha k$ is integral. Choose a $d$-set $D$ outside $Q\cup F$ and a $z$-set $Z$ inside $Q$, where $z=k+c-a-d$. Require $Z$ to include the $v$ prescribed $Z_0$ and exclude the other $B_0$ marks. Set
$$
 X=D\cup F_X,\qquad P=X\cup Z,\qquad Y=Q\setminus Z
$$
where $F_X$ consists of the $a$ points of $X_0$. Require $F\cup B_0$ to miss $D$, the rows of $D$ to miss $P$, and the other $N-d$ rows of the $N=n-k-t$ exterior choices to hit $P$. Each of the $N$ rows is already conditioned to hit $Q$. Thus the conditional chance of missing $P$ is
$$
 \rho=2^{-(k+c)}(1-2^{-(k-z)})/(1-2^{-k}).
$$
The second mean is
$$
 \binom Nd\binom{k-b}{z-v}2^{-(t+b)d}\rho^d(1-\rho)^{N-d}
 =\exp\{k[H(\alpha)-(t+b)\alpha\ln2]+o(k)\},
$$
where $H$ is binary entropy in natural units. The rate is positive by the choice of $c$.

For two second choices let $i,j$ be the overlaps in $D,Z$, with independent hypergeometric masses $p_i,q_j$ on the available choices. Put $e=d-i$, $f=z-j$. The normalized joint contribution is bounded by
$$
 p_i q_j\,2^{i(t+b+a+i+j)}\exp(d2^{-e-f}+o(1)).
$$
The first $t+b$ positions in the exponent come from common zeros into $D$ from the marked sources. The other saving is $|P\cap P'|$ per shared row. Outside $D\cup D'$ a double miss has conditional probability at most $2^{-(k+c)-e-f}/(1-2^{-k})$. Dropping the cross hit conditions costs $1+o(1)$, uniformly.

At $i=0$ the sum is at most $1+o(1)$. For $1\le i\le d/2$ use $p_i\le(d^2/N)^i$ and the deficit $e\ge d/2$. For $i>d/2$ use $p_i\le2^d(d/N)^i$, obtaining $\exp(O(k)-i(e+f)\ln2)$, exponentially small for $e+f$ above a sufficiently large constant. For bounded $e+f$ insert
$$
 p_i=\frac{\binom de\binom{N-d}e}{\binom Nd},\qquad
 q_j=\frac{\binom{z-v}f\binom{k-b-z+v}f}{\binom{k-b}{z-v}} .
$$
The rate per $k$ is at most
$$
 -H(\alpha)+(t+b)\alpha\ln2-\alpha(e+f)\ln2
             -\alpha(1-2^{-e-f})+o(1)<0 .
$$
This proves conditional concentration.

### Completion

The linear groups are $D$, the ordinary $Y$ and the ordinary $Z$, of leading sizes $\alpha k,\alpha k,(1-\alpha)k$. Split them as in Section 3. Every ordinary $Q$ row sees each $D$ piece, and every $D$ row sees each ordinary $Y$ piece with high probability. The marked loops supply hit 2 on $Y_2$ without hitting $P$. The remaining exceptional rows are silent.

Exterior rows already hit both tests. Separate as auxiliary groups those missing the ordinary part of $P$ or the ordinary part of $Q$. Missing both has expected count $o(1)$ since the three linear groups together have size $(1+\alpha)k+O(1)$. Each possible auxiliary cell specified by which of the two unions is missed and the bits towards individual points has mean $\Theta(k)$, and hits every piece in the third group with high probability. The bulk is conditional on hitting both ordinary unions. These are the only unions of whole groups with leading weight one since $2\alpha<1$. As in Section 3, partial selections and auxiliary groups give binomial fluctuations and separate the missed totals. All columns into auxiliary and bulk groups are fresh. Apply the completion argument and Cauchy–Schwarz first conditionally for the second selection, then for the first selection.

## 5. The four cases with a dense hit pattern

Consider `03/0/3/-`, `03/0/13/-`, `03/0/3/0` and `03/0/13/0`. Only `03/0/3/0` is free. The other three are negligible.

### Necessary tests

Let $P=X\cup Z$ have size $k$. The rows missing $P$ are exactly $T=P\cup O_0$ with size $s=k+f$ and $f\ge1$. No point of $T$ can send an edge to $Y$. Hence $Y$ lies in the set $W$ of points outside $T$ receiving no arrows from $T$. Put $L=\log_2 n$. For a choice of $P,T$ the first test, specifying exactly the rows missing $P$, gives expected count
$$
  \binom{s}{k}B(n,2^{-k};s).
$$
Conditional on this test, $|W|$ is binomial with parameters $n-s,2^{-s}$, independently of the bits from outside $T$ into $P$. Its mean is at most $\lambda 2^{-f}$ for $\lambda=n2^{-k}$.

We can restrict to $k\le 3L$ by independence of $P$. For $s>20L$ multiply the expected count by $n2^{-s}$ for nonempty $W$. The sum vanishes since $\binom{s}k\le 2^{sH_2(3/20)}$ with binary entropy $H_2(3/20)<0.61$. For $s\le20L$ we may assume $|k-L|\le 4\log_2 L$. Outside it the first mass at mean at least $L^4$ or at most $L^{-4}$ dominates $2^s$ by a binomial tail bound.

Write $y=|Y|$. If $y\ge L/100$, we may restrict to $f\le\sqrt L$. Indeed when $f>\sqrt L$ the binomial upper tail for $|W|$ is $\exp(-\Omega(L^{3/2}))$ or smaller. Now there are only $2^{o(L)}$ in the combinatorial factor $\binom{s}{k}$, and $s=L+o(L)$. The first mass excludes $\lambda>1.02L$ at exponential cost. Because $f\ge1$, a further exponential tail excludes $|W|>0.55L$. If $Y_1$ is required, take $v\in Y_1$. Its row misses $Z$ and all of $Y$. Conditional on $W$ and the initial test, the number of misses from $v$ into $P$ is at most $0.55L$ and that into $W$ at most $0.33L$, outside an exponentially unlikely event. This follows from binomial tails with fair bits, conditioning the first on at least one hit and taking a union over $v\in W$. The $W$ test used only sources in $T$, so these estimates include loops. Consequently $|Q|=|Z|+y\le0.88L$. With $Z$ absent we already have $|Q|\le0.55L$.

In either case this is impossible with high probability. At most $s+y$ points can miss $Q$. Uniformly over sets $Q$ of size at most $0.99L$, more than $21L$ points miss $Q$ with high probability, by a binomial lower tail at mean at least $n^{0.01}$ against $\exp(O(L^2))$ choices.

If $y<L/100$, the same bound forces $|Z|>0.98L$. Thus only the case with $Z$ present and $Y_1,Y_3$ both required remains to exclude. Choose two distinct points of $W$, the first missing $Z$. This first row can hit at most $k-|Z|<0.04k$ points in $P$. The choice costs at most
$$
    n^2 2^{-2s} \, 2^{-(1-H_2(0.04))k+O(1)}
$$
in conditional expected count, since hitting $P$ has probability tending to one. This bound allows the choice of $Z$ to depend on the row. The sum over $f$ after multiplying by the first count uses
$\sum_{f\ge0}\binom{k+f}f4^{-f}=(4/3)^{k+1}$.
Since $1-H_2(0.04)>\log_2(4/3)$ and $n2^{-k}\le L^4$, the full sum vanishes.

### Realization with $Z$ and no $Y_1$

Take $n=k2^k$ and the same initial test with $f$ the fixed demand for $O_0$. Its count concentrates by [the exterior layer lemma](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions). Name a fixed number of $X$ points in $P$ by order and give the rest membership $Z$. Set $Y=W$. For a specified successful candidate $|Y|\sim k2^{-f}$ with high probability. All points of $T$ already miss both predicates. Keep $X,O_0$ as singletons, split $Z$ by the bits to $O_0$ and by independent labels. Each $Y$ point hits all linear $Z$ pieces with high probability. Split $Y$ by its bits towards the individual points and by independent labels. The remaining exterior points missing $Z$ form $R$. They hit $X$ and, with high probability, all $Y$ pieces. Give them membership zero and split by bits towards the individual points.

Every feasible $R$ or $Y$ piece has mean of order $k$. For $Y$ use the incoming test of probability $2^{-s}$, and for $R$ use a miss of $Z$ and a nonempty word on $X$, conditional on hitting $P$ and failing the incoming test for $Y$. More precisely, before imposing the high-probability hits on the large pieces, the joint counts of these cells are multinomial, independent of the internal split of $Z$. A missed sum involving any of them has binomial fluctuations with variance of order $k$. All other missed sums for a bulk row save a linear part of $k$ by hitting $Z$. Split bulk rows as in Section 3. They have membership zero and hit both predicates through $Z$.

The only exposed bits into $Y,R$ and the bulk that require care are **from $T$**. Into $Y$ they are all zero. Into $R$ and the bulk the columns from $T$ are independently conditioned to be nonzero. All further classifications of the destination points used bits from outside $T$, or independent labels. Any fixed row of $T$ therefore hits each such linear or larger piece with high probability. The other required columns are fresh from outside $T$. This proves the bounded-image construction.

## 6. Implication for disjoint tests and finite audit

The exact-support classification now reads as follows. Counts are ordered, so exchanging the predicates usually gives another entry. The disjoint universe is the set of nonempty subsets of the twelve rows with membership 0, 1 or 2.

| Domain | Total | Zero | Free | One row limited to one | Silent total limited to two | Open |
|---|---:|---:|---:|---:|---:|---:|
| Disjoint | 4,095 | 2,415 | 1,634 | 4 | 42 | 0 |
| All pairs | 65,535 | 36,655 | 28,712 | 12 | 70 | 86 |

The earlier cases come from [the cumulative sieve](TWO_BIT_RULES.md) and [the subsequent recovery exclusions](COLOUR_RECOVERY.md). Each new case is checked for agreement under exchange and on previously settled overlaps. The last column counts unresolved arbitrary demands. Its 86 entries form 43 orbits.

To obtain the coloured principle for disjoint tests, fix a finite bound on the number of colours. For each row ask for one point for each distinct colour occurring on that row. There are only finitely many possible demands. Except on one negligible event all realized demands meet their upper bounds and avoid zero supports. The positive image constructions supply all of them, including the two shared silent positions. Extra points can reuse a permitted colour of their row. Both directions of coloured support coverage follow. This is the premise used by `disjoint_pair_fmp`. There is no claim of a uniform counterframe size as demands grow.

The [decision procedure](../experiments/palette_capacity.py) guesses the truth of universal subformulas and tries every consistent letter vector and hit mask. The memberships must equal the local evaluations of the two operands. A universal truth must hold at every selected vector. A universal falsity and a failure of the goal each require a witnessing vector. On unbounded rows all permitted vectors may coexist. For a single bounded row choose just one vector. For the silent bound, two different silent rows get one each, or a single silent row may get two. It suffices to try selections of the largest allowed size available on each bounded row, as adding permitted vectors cannot destroy an existential witness. Equal witness lists on the same row can be identified. Induction on subformulas proves correctness as in [the earlier decision argument](COLOUR_CAPACITY.md#8-decision-procedure-and-checks).

For example `03/1/1/-` has only one silent row, $O_0$. Require this support and two different assignments of extra letters on $O_0$. These demands can be met. Three pairwise incompatible assignments on that row instead give a negligible event. The audit tests this change both on rows and through formulas.

## 7. A fractional cover criterion for any fixed number of predicates

The capacity of two has a version with many tests. In this section $A,B$ are disjoint nonempty **masks of attributes**, $J=A\cup B$. A vertex has membership mask $M$ and hit mask $H$, the union of the memberships of its successors. A support has the following shape.

* $(0,J)$ and $(B,A)$ are required. $(0,0),(B,0),(J,0)$ are optional.
* Every other row is $(M,A)$ or $(M,0)$ for some nonempty $M\subseteq A$.

Fix positive demands on the rows present. Let $t$ be the sum on all rows of hit zero. Let $\mathcal C$ consist of the nonempty $M\subseteq A$ with row $(M,A)$ present. Compute the fractional covering number
$$
 \tau=\min\left\{\sum_{M\in\mathcal C}u_M:
   u_M\ge0,\quad\sum_{M\ni i}u_M\ge1\quad(i\in A)\right\}.
$$
Set $\tau=\infty$ when there is no cover. Write
$$
 F(v)=(1+v)\log_2(1+v)-v\log_2 v .
$$
**Claim.** There is a positive image meeting the demands exactly in support and at least in multiplicity if $\tau<\infty$ and $F(\tau)\ge t\tau$. Otherwise the probability of the demanded support tends to zero.

Thus three disjoint singleton masks covering $A$ permit one silent point. Four such masks do not. In contrast the complements of singletons on $d\ge2$ attributes give $\tau=d/(d-1)$ and permit one. Summing all $d$ covering inequalities gives the lower bound in the latter example, attained by equal weights.

### Necessity

Collapse all memberships strictly on the $A$ side to bit 1 and all on the $B$ side to bit 2. The full membership has both bits. Hits collapse consistently because these two projections commute with union. There must be an $A$-side point as $(B,A)$ sees $A$ without $B$. Section 2 therefore gives at most two silent points with high probability. In the rest of the upper bound suppose $1\le t\le2$. If $t=0$, every attribute of $A$ must already have a supplier in $\mathcal C$ for $(B,A)$ to exist.

Let $Q$ be all points with a $B$ attribute, of size $K$, and $T$ all rows missing $Q$, of size $s$. Then $Q\subseteq T$ and $T\setminus Q$ consists of the $x$ points with nonempty membership contained in $A$ and the $c\le2$ silent points of membership zero. The remaining points are all $(0,J)$. For fixed $K,s,c$ the union bound for this partition and $t$ designated silent points is
$$
  B(n,2^{-K};s)\binom{s}K\binom{s-K}c\binom st\,2^{-tx}.
$$
This uses only that the designated rows miss all $x$ points outside $Q$ bearing $A$ attributes. It need not enumerate the fine membership labels. The test $T$ used only columns of $Q$.

We have $K\le(1+o(1))L$ with high probability since $Q$ is independent and $L=\log_2 n$. For instance, exclude size $\lceil L+\sqrt L\rceil$ by its first moment. The terms $s>20L$ sum to $o(1)$ by $\binom{s}K\le2^{sH_2(3/20)}$ and $x\ge s-3L-2$. With high probability every set of at most $L-4\log_2 L$ points is missed by more than $20L$ rows, by the uniform binomial lower tail argument of Section 5. Thus each attribute of $A$ has at least $L-O(\log L)$ suppliers, since every point outside $T$ hits that attribute. At most two suppliers are silent. Consequently $\mathcal C$ covers $A$, and division of the nonsilent counts by $L-O(\log L)$ gives a feasible fractional cover. In particular $x\ge(\tau-o(1))L$.

The logarithm to base two of the last union bound, discarding the binomial mass, is at most
$$
   K F(x/K)-t x+O(\log L).
$$
Here $c$ is bounded. As $F(v)/v$ is strictly decreasing for $v>0$, a strict violation of the proposed inequality makes the bound exponentially small in $L$ uniformly over these polynomially many choices.

### Sufficiency and the equality case

A finite covering number is a rational $\tau=a/b$ in lowest terms, by taking an optimal vertex of the rational linear program. The inequality can be checked with integers:
$$
   (a+b)^{a+b}\ \ge\ 2^{ta}a^a b^b .
$$
Equality forces $a=b=1$, since any prime dividing $a$ or $b$ is coprime to $a+b$, and hence $t=2$. More generally $\tau=1$ implies $A\in\mathcal C$, as a unit total must put all positive weight on sets covering every attribute.

For $\tau=1$ apply Section 3 in the projected masks with no hit-2 rows. Reserve a fixed number of $X_1$ points by order for all demanded proper memberships with hit $A$. Give all other $X_1$ points membership $A$. Label the silent points according to demand. Require all nonsilent points to hit the ordinary full-$A$ group. For the linear active groups this holds with high conditional probability. For exterior rows the group has size $k+\lceil\log_2 k\rceil-O(1)$, as in Section 3, so requiring the hit has probability bounded below. The extra individual points are included in the partition signatures. This supplies all attributes in $A$ and no additional ones on the active nonsilent rows.

For $\tau>1$ and strict inequality choose a fixed $\beta>\tau$ sufficiently close that $F(\beta)>t\beta$. Choose positive weights on all masks of $\mathcal C$ summing to $\beta$ and covering each attribute with weight strictly above one, by scaling a feasible optimum and distributing the remaining slack. Fix the silent counts as demanded, with $z$ points of full membership, $c$ silent exterior points. Take $K=k+z$, $x=\lfloor\beta k\rfloor$ and $n=\lfloor(1+\beta)k2^K\rfloor$. Use Section 3 with $y=k$, no hit-2 points, and the new $x,n$. The count requires exactly $T$ to miss $Q$ and only the specified silent points of $T$ to miss the $A$ side. Exterior points must hit both sides. The logarithm of the mean to base two is
$$
   k(F(\beta)-t\beta)+O(\log k).
$$
Indeed $n2^{-K}$ equals $s+O(1)$, all mark choices contribute polynomial factors and $n2^{-x}=o(1)$. The overlap estimates in Section 3 still apply. In the far range $s=O(k)$ and $n2^{-K}=\Theta(k)$. In the near range there are no hit-2 exceptions, $T'$ is determined by $Q'$, and at equal $Q$ the potential silent positions are restricted by the same more-than-$c$ condition. The second moment is again $O(\mu^2+\mu)$.

Assign the ordinary $A$-side points independently to their membership types in the proportions given by the weights divided by $\beta$. With high probability every attribute is carried by at least $(1+\epsilon)k$ of these points for some fixed $\epsilon>0$. The probability that some exterior row misses an attribute of $A$ is then $O(n|A|2^{-(1+\epsilon)k})=o(1)$, even conditional on the original exterior hits. In completing the image we may require this additional event at the end. Include the membership types in the internal splits. For the threshold check a whole ordinary $A$ group now has size above $k$ by a linear margin. A partial selection has the same binomial fluctuations as before because the labels are independent with fixed positive probabilities. The treatment of rows missing the ordinary $B$ group is unchanged. Thus a fixed positive image exists.

## 8. Reproduction

Run the following from the review root. The first command includes all earlier audits in the dependency chain.

```sh
python experiments/verify_palette_capacity.py --replay
python experiments/palette_capacity.py --rows '[[0,0,2],[0,3,1],[1,1,1],[2,1,1]]'
python experiments/palette_capacity.py --rows '[[0,0,3],[0,3,1],[1,1,1],[2,1,1]]'
python experiments/palette_capacity.py --query '{"tests":["p","q"],"formula":["not",["and","p","q"]]}'
```

For `--rows` use integer bit masks and triples of membership, hit, demand. A result of `unknown` is possible beyond the stated ranges. For `--query` the disjointness guard is implicit. Formulas use nonempty string letters and prefix arrays `not`, `and`, `or`, `dia`, `U`. The solver gives a labelled support certificate when the guarded implication fails. It does not compute an adjacency matrix. The fractional-cover solver enumerates basic feasible solutions with exact rational arithmetic and is intended for small families. The verification of overlap bounds, completion arguments and the asymptotic classification requires separate mathematical review.
