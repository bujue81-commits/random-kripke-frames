# Minimum orders for six disjoint reserve tables

**Hand proof for review.** We use [the two-reserve construction](DISJOINT_RESERVES.md), including its placement estimates. The lower bounds below are uniform over assignments and sample sizes. The upper bounds use selected subsequences. The [17-point Lean argument](../RandomKripke/KernelSeventeen.lean) separates the deterministic steps from its two probability inputs. None of the six asymptotic minimum assertions is currently an unconditional Lean theorem.

## 1. The six tables

Require four disjoint nonempty tests $A,B,C,D$. Use $CD$ for the pair of reserve hits and $0$ for neither. The mark $B$ sees $CD$, and $D$ sees $C$ alone. Both $A,C$ have a row seeing $CD$. Exactly one of $A,C$ also has a row seeing only $C$. Write $U$ for the points in this last row, $A_1=A\setminus U$ and $C_1=C\setminus U$. No internal point sees $A$ or $B$. Exterior points have no membership, see $A$, and for every reserve hit in the following table both choices of the mark bit occur. No other rows occur. Every demand is one.

| Location of $U$ | Upper, $C,CD$ | Middle, $C,CD,D$ | Lower, $C,CD,D,0$ |
|---|---:|---:|---:|
| $A$ | 17 | 43 | 25 |
| $C$ | 13 | 43 | 21 |

**Claim.** Each entry is the least order of a positive image realizing the table. By the [positive image characterization](../RandomKripke/AlmostSureFMP.lean) it is also the least order of a counterframe validating the entire almost sure logic for the formula excluding that exact table. The formula is the negation of the conjunction asserting that all points have listed rows and each listed row occurs, as in [Section 7](DISJOINT_RESERVES.md#7-a-sharp-17-point-example). The table has only 9, 11 or 13 distinct rows. The extra distinctions needed in a positive image account for the larger orders.

## 2. Attainment

Use the notation of [Sections 4–6](DISJOINT_RESERVES.md#4-exactly-one-membership-allows-misses), with $b=1$, $k=\ell 2^\ell$, $n=k2^k$, $|D|=\ell$, $t=|C\cup D|$ and
$$
          \ell+\sqrt\ell\le u=|U|\le\ell+2\sqrt\ell .
$$
There are five internal pieces $U,A_1,\{x\},C_1,D$ where $B=\{x\}$. The destinations in $C$ are seen by every internal point with high probability. For $U\subset C$ this uses $k2^{-u}=o(1)$. The internal sources hitting $D$ are $A_1,x,C_1$.

**Upper and lower.** The [unit targets](DISJOINT_RESERVES.md#7-a-sharp-17-point-example) have eight exterior vertices hitting both $A_1,C_1$ with arbitrary bits on $U,x,D$. For $U\subset A$ there are also four vertices missing $A_1$, hitting $U,C_1$ and choosing the two remaining bits freely. In the lower window add eight vertices missing $C_1$, hitting $A_1$ and choosing the other three bits freely. Every source hits all exterior vertices. This gives the four indicated orders.

**Middle.** Use the following narrower range, valid for either location of $U$.
$$
    t=\log_2 n+s,\qquad \sqrt\ell/4\le s\le\sqrt\ell/2.             \tag{1}
$$
The expected number $\mu$ of successful outer placements in this interval is $\Theta(\sqrt\ell)$ by the local binomial estimate at displacement $O(\log k)$. Each specified placement in this range still supplies an inner set with the displayed restriction on $u$ with probability $\Theta(1/\sqrt\ell)$. Thus $\mu/\sqrt\ell$ is bounded above and away from zero. The outer second moment in [Section 6](DISJOINT_RESERVES.md#6-passing-from-one-placement-to-the-random-frame) applies unchanged. Its conclusion only needs this ratio bounded below by a positive constant. Indeed, if $Z'$ counts completed placements, $\mathbb E Z'\ge c>0$ and $\mathbb E[(Z')^2]\le\mathbb E Z+(\mathbb E Z)^2+o(1)=O(1)$.

We verify the required conditional completion. For exterior rows missing $C_1$ and hitting $A_1$, the table gives the order of the mean **per mark bit**. This follows by multiplying the number of trials by the costs of missing $C_1$ and of each missed small set. Hits of nonempty groups cost bounded factors.

| Location of $U$ | Neither $U,D$ | $U$ alone | $D$ alone | Both $U,D$ |
|---|---:|---:|---:|---:|
| $A$ | $2^{-s-u}$ | $2^{-s}$ | $2^{\ell-s-u}$ | $2^{\ell-s}$ |
| $C$ | $2^{-s}$ | $2^{u-s}$ | $2^{\ell-s}$ | $2^{u+\ell-s}$ |

In either case the two mark classes of exterior points with reserve hit $D$ have size $\Theta(2^{\ell-s})$ with high probability. Call them $Z_0,Z_1$. They have size $o(k)$ and grow faster than any fixed power of $\ell$. When $U\subset C$, the four surviving classes in the two columns involving a hit of $U$ have size much larger than $k$, since
$$
                        2^{u-s}/k\ \ge\ 2^{\sqrt\ell/2}/\ell .
$$
When $U\subset A$, the four other exterior classes instead come from rows missing $A_1$ and hitting $U,C_1$, with each mean at least a constant times $k2^{u-\ell}$. All the disappearing entries in the table have mean $o(1)$. The chance of a row missing both $A_1,C_1$ is negligible even after summation. This accounts for all six exterior classes outside the rows hitting both regular pieces.

These six classes together have polynomial size in $k$. Every source in them or in the internal set hits both $Z_0,Z_1$ with high probability via fresh exterior columns. Among the remaining rows hitting $A_1,C_1$, each of the eight choices on $U,x,D$ occurs with all four patterns on $Z_0,Z_1$. The expected sizes after this last split are $2^{k-o(k)}$ or larger. For example, first expose all internal destinations. Each of the eight original classes has size at least $2^{k-O(\log k)}$ with high probability. Then the fresh bits to $Z_0,Z_1$ cost at worst a constant times $2^{-|Z_0|-|Z_1|}$. Binomial tails give more than $2k$ points in each final class. All classes other than $Z_0,Z_1$ are now hit by every source with high probability, using the remaining fresh columns and $O(n2^{-2k})=o(1)$. This yields the fixed target of order
$$
                           5+6+8\cdot4=43 .
$$
In the wider middle window of Section 4 the mean $2^{u-s}$ for $U\subset C$ is instead $o(k)$. Two more classes then require separate hit bits, explaining the larger order $5+6+8\cdot16=139$ from that construction.

## 3. Uniform estimates for lower bounds

Return to arbitrary $n$. Write $L=\log_2 k$. We work on the high probability restrictions from [Section 2](DISJOINT_RESERVES.md#2-the-two-scales-and-necessity). There are boundedly many possible $k$, mean $O(\sqrt k)$ successful placements in total and mean $O(1)$ for each $(k,t)$. Use $B=\{x\}$, $\ell=|D|$, $u=|U|$ and $V$ for the exterior. For a fixed placement and its blank set $E$, candidates $D$ are counted with just independence and the compulsory hitting condition in (1) of that section. We record three consequences.

1. Uniformly over realizations we may impose
   $$
      0.9L\le\ell\le1.01L,\qquad cL\le k2^{-\ell}\le C L,
      \qquad L/20 < u\le K L                                      \tag{2}
   $$
   for fixed constants $c>0$ small and $C,K$ large. For the middle inequality use the comparison with $\operatorname{Bin}(k,2^{-\ell})$ from (3) of that section. Outside this range of means its mass at $\ell$ is $O(k^{-3})$ by taking $c$ sufficiently small and $C$ sufficiently large. For example the upper tail is bounded by $(e c/0.9)^{0.9L}$ for small means, and the lower tail by $\exp(-C L/8)$ for large means. Given the inner event at a specified $D$, the size $u$ is binomial with mean at most $2CL$, since its sources were not required to hit $D$. The upper tail at $KL$ is $O(k^{-3})$ for large $K$. These errors survive summation over $\ell$ and the expected placement count. The lower bound on $u$ is the [uniform independent subset estimate](RESERVE_INTERNAL.md#8-an-obstruction-from-an-independent-reserve-subset), since only $U$ outside $D$ among the internal points misses $D$.
2. For any fixed $H$, within $|t-\log_2 n|\le H L$ we may further impose
   $$
                     0.9\ell\le u\le1.1\ell.                       \tag{3}
   $$
   Indeed the mean number of placements per $t$ is $O(1)$ here. If $k2^{-\ell}$ differs from $\ell$ by over $0.04\ell$, the inner first moment is $\exp(-\Omega(L))$ by the binomial comparison. Otherwise the conditional binomial tail for $u$ outside (3) is $\exp(-\Omega(L))$. Summing over $O(L)$ sizes for each of $t,\ell$ is harmless. In this band any further per-candidate error bounded by $k^{-\eta}$ with fixed $\eta>0$ also vanishes in the sum. These estimates are unconditional bounds on the occurrence of bad witnesses. No exterior rows have been conditioned on having the desired table.
3. Put $\lambda=|V|2^{-t}$ and $\beta=(2^\ell-1)\lambda$. These are the expected numbers of exterior rows hitting neither reserve and hitting $D$ alone, respectively. We will use the following summation rule. For fixed $\ell$, either parameter $v=\lambda,\beta$ halves up to the factor $|V|/n=1+o(1)$ as $t$ increases. Thus $\sum_t\min(v,\exp(-c_1 v))=O_{c_1}(1)$ for any fixed $c_1>0$. By (3) of Section 2 of the classification, the sum over $\ell$ of the suprema in $t$ of the inner first moments is $O(L^{-1/2})$. Consequently we can discard any failure for a specified candidate bounded by a constant times $\min(v,\exp(-c_1v))$. This includes requiring a row of mean $v$ to exist while another of mean at least $c_1v$ is absent. Independence between these two events is unnecessary.

## 4. Counting distinguishable points

All distinctions below are made by membership and by hits on classes defined by earlier distinctions. In particular
$$
  A_1=A\cap\Diamond D,\quad C_1=C\cap\Diamond D,\quad
  U=(A\cup C)\cap\neg\Diamond D .
$$
Such predicates commute with pullback along a surjective bounded morphism. This follows inductively from Boolean operations and the successor-image condition. If with high probability **every** realization needs $r$ distinct profiles, any positive image carrying the table has at least $r$ vertices. Otherwise pullback along the map to that image would contradict the high probability event on a subsequence of positive probability.

There are always five internal profiles. Call an exterior source hitting both $A_1,C_1$ a regular exterior source. By (2) the eight regular profiles corresponding to the bits on $U,x,D$ each have at least $2^{k-O(L)}$ points with high probability. Conditional on the internal data for a specified candidate, each trial has probability at least a constant times $2^{-u-\ell}$. The binomial tails absorb the expected placement count and every candidate counted by its inner event.

For $U\subset A$ there are also four profiles missing $A_1$ and hitting $U,C_1$, by the same proof as in [the 17-point lower bound](DISJOINT_RESERVES.md#7-a-sharp-17-point-example). The weakest mean is bounded below by a constant times $k2^{u-\ell}\ge k^{0.04}$. This already proves the two upper-window lower bounds.

We use two ways to refine the regular profiles.

* Suppose one or two nonempty disjoint exterior sets of total size at most $k/2$ have been defined by membership and hits on internal sets. Expose the edges to the internal set first. The chosen exterior columns are fresh. Every regular profile has all bit patterns on those sets with high probability. Indeed each pattern has conditional probability at least $2^{-k/2}/4$ per source. The error for a missing pattern is exponentially small in $2^{k/2-O(L)}$. We only use fixed definitions of the sets. The estimate is uniform over placements and inner candidates.
* When $U\subset C$ we may also refine by hits on $A^-=A\cap\neg\Diamond U$. With high probability $|A^-|\le k/4$ for every candidate satisfying (2), by the binomial tail for edges from $A$ into $U$. These edges are fresh given $D,U$ and the inner event. If $A^-$ is nonempty then every regular profile occurs both hitting and missing $A^-$, while hitting $A\setminus A^-$. This uses the uniform nonzero core word, at cost at most a fixed factor times $2^{|A^-|}$ in the reciprocal probability. Each refined class still has at least $2^{3k/4-O(L)}$ points. The preceding exterior-column argument still applies to these classes.

### Middle tables

No exterior row misses both reserves. The two $D$-only mark classes $Z_0,Z_1$ must both occur. For this support, uniformly with high probability,
$$
      \log_2 n-\tfrac12\log_2 L\le t\le \log_2 n+2L .
$$
Below the band the required absence of empty hits costs $\exp(-\lambda)$, summable with a vanishing sum since $\lambda\ge(1-o(1))\sqrt L$ at the boundary. Above it, the required presence of a $D$-only hit costs at most $\beta$, whose sum in $t$ is $O(k^{-1}/L)$ by (2). The per-size placement mean and the inner sum in item 3 justify both truncations. Throughout the band, $\beta=O(k/\sqrt L)$ by (2). A binomial tail makes $|Z_0|+|Z_1|\le k/2$ uniformly with high probability. The first refinement thus gives $8\cdot4=32$ regular profiles.

When $U\subset A$ we have the four additional profiles missing $A_1$. Together with $Z_0,Z_1$ and the internal profiles this gives 43. When $U\subset C$, if $A^-$ is nonempty the two refinements together already give 64 regular profiles. Otherwise we may assume $u\ge\ell$. Indeed for $u<\ell$ the probability that all $A$ hit $U$ is at most $\exp(-(k-1)2^{-\ell})=k^{-\Omega(1)}$, negligible in this band by item 2. Now consider rows missing $C_1$ and hitting $U$. For each mark bit, their mean with a miss of $D$ is $\lambda(2^u-1)/2\ge\beta/2$, and with a hit of $D$ it is even larger. All four profiles occur by item 3 with $v=\beta$, since the $D$-only hit is required. They are distinct from $Z_0,Z_1$. Thus the bound is again $5+32+2+4=43$.

### Lower tables

When $U\subset C$, the four profiles missing $C_1$ and hitting $U$ have means at least $\lambda/2$. They all occur by item 3 with $v=\lambda$, since an empty reserve hit is required. There are four more profiles missing $C$ entirely by the table. This gives $5+8+4+4=21$.

Suppose $U\subset A$. In addition to the five internal, eight regular and four profiles missing $A_1$, the table gives at least four profiles missing $C$. If any definable nonempty exterior set used below has size at most $k/2$, the first refinement doubles the eight regular profiles and proves more than 25. Otherwise we show that all eight profiles missing $C$ and hitting $A_1$ must occur, with $U,x,D$ arbitrary.

For each of these eight profiles the mean is at least a constant times $\gamma=\lambda 2^{-u}$. If $t<\log_2 n-(K+3)L$, then $\gamma\ge k^3/2$ by (2), so all eight occur uniformly. For $t>\log_2 n+2L$ the required empty hit has vanishing total probability by summing $\lambda$. We are left in the band of item 2, with $H=K+3$. When $\gamma\ge\epsilon L$ for any fixed $\epsilon>0$, each missing-profile probability is $k^{-\Omega(1)}$, negligible in that band.

Fix $\epsilon<c/8$ for the constant $c$ in (2). When $\gamma<\epsilon L$ and $\lambda\le\sqrt k$, the exterior set missing both reserves is nonempty by the table and has size at most $k/2$ with high probability. For $\lambda>\sqrt k$ instead take the exterior set missing both $U$ and $C$ but hitting $D$. Its mean is
$$
       \gamma(2^\ell-1)
       \frac{1-2^{-|A_1|}}{1-2^{-|A|}}.
$$
This is below $k/4$ by (2) and the choice of $\epsilon$. It is at least a constant times $\sqrt k\,2^{-0.1\ell}$ by (3), hence grows as a positive power of $k$. Binomial tails give a nonempty set of size at most $k/2$ uniformly. This finishes the last case, proving $5+8+4+8=25$ as the minimum.

## 5. Verification boundary

The six orders are hand results. The finite audit in [disjoint_reserves.py](../experiments/disjoint_reserves.py) expands each target, checks its original support and counts the profiles separated by successive refinements. Both orientations are tested. In each case membership starts with five classes, one round gives the 9, 11 or 13 rows, and round two separates all vertices. The wider middle window for $U\subset C$ gives 5, 11, 43, 139 classes in successive rounds. The [valuation criterion](ALMOST_SURE_FMP.md#a-criterion-using-only-valuations-on-the-sample) explains why an additional split can force a larger image. These computations check the exhibited graphs and cannot rule out smaller positive images. The uniform probability argument in Sections 3 and 4 is essential for that exclusion.
