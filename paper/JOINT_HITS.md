# Three membership patterns and simultaneous hits

**Research draft for independent review.** In the fair directed model including loops, each ordered pair is an independent fair bit. A positive image is a fixed nonempty finite frame onto which the random frame has a surjective bounded morphism with positive limsup probability. Such frames validate the entire almost sure logic, including the universal modality $U$. All limits are as the number of vertices tends to infinity. The [Lean module](../RandomKripke/ThreePatterns.lean) proves the equivalence in Section 1 and the logical reductions. The probability classification for simultaneous hits and the earlier disjoint-pair classification are hand proofs.

Fix any finite number of tests. Record at each vertex its membership mask $M$ and the union $H$ of memberships of its successors. An exact support lists precisely the pairs $(M,H)$ present. Demands are fixed positive lower bounds on their multiplicities. A support is free when every such demand vector occurs on a positive image. A zero answer means that realization in the sample has probability tending to zero. These outcomes are incompatible for a given demand vector, by pullback under a surjective bounded morphism.

We address two restrictions separately.

1. **At most three memberships.** At most three different masks $M$ occur, with arbitrary hits. This includes partitions into three colours, and allows any number of tests formed as unions of the three parts.
2. **Simultaneous hits.** With $J$ the union of all membership masks, each vertex has $H=0$ or $H=J$. There is no bound on the number of different memberships. A linear program determines the nontrivial bounds. Every positive integer occurs as an exact finite bound on one row.

The restrictions can be expressed in the modal language without adding distinct local diamond operands. Neither covers the unrestricted FMP. In particular the first restriction counts truth patterns, not test names. The second requires that all nonempty tests have identical sets of predecessors, a stronger hypothesis than simply having at most two distinct hit masks.

## 1. A reduction for three memberships

**Equivalence (Lean).** For every fixed test count and every fixed auxiliary colour bound, consider the following transfer property. With probability tending to one, every test assignment having at most three membership masks, with any auxiliary colouring, is matched on some positive image with exactly the same triples $(M,H,\text{colour})$. Requiring this for all test counts and colour bounds is equivalent to requiring coloured transfer just for **two disjoint tests**.

Here is the argument in `three_patterns_iff_pair`. The reverse implication from the general property to disjoint pairs follows since their membership masks are $0,1,2$. The Lean result `capacity_to_colours` also proves for any restriction that one can package all memberships and hits into the auxiliary colours. Thus `capacityPrinciple` and `colouredPrinciple` are interchangeable, with a possible change to the auxiliary colour bound.

For the main direction, label vertices by one of three colours according to their membership masks, allowing unused colours. Transfer of a partition with auxiliary colours gives transfer of any family of unions of its parts because a hit on a union is a hit on at least one of its parts. Call a colour **common** if every vertex sees it.

* With high probability every three-colouring has a common colour. Otherwise choose one vertex missing each colour. A common successor of these at most three vertices can have none of the three colours. The common-neighbour event used in Lean holds uniformly over the choices.
* With exactly one common colour, erase it and transfer the two remaining disjoint predicates with the auxiliary colours. Each retained colour is still missed somewhere by exact transfer. Every positive image has a two-way centre by [the noncentral exclusion](../RandomKripke/NoncentralLimit.lean). Since every vertex sees this centre, the centre belongs to neither retained class. Assign the erased colour to every unmarked vertex on the image. All vertices now see it. This gives both directions of exact row matching.
* With at least two common colours, transfer follows from the [profile construction](INDEPENDENT_TESTS.md#2-exact-simultaneous-copying-on-profile-frames) on the simultaneous high-probability events of two-step reachability and absence of a kernel. A kernel here is a set consisting exactly of the vertices missing it, loops included. Details follow.

In fact `partition_one_exception` covers **arbitrarily many** colours of which at most one fails to be common. If the exceptional colour $r$ is absent or common, put all present colours on the complete new part of the profile frame. Otherwise take a point missing $r$ and one of colour $r$. A two-step path supplies an intermediate point outside $r$ hitting $r$. If some point outside $r$ misses $r$, put all colours except $r$ on the new part. A new cell can copy one of these two outside points according to whether its outgoing old neighbours include $r$. All common colours have eligible representatives. If every point outside $r$ hits $r$, some point of $r$ hits $r$ as well, by absence of a kernel. Now all colours have representatives hitting every colour, and the outside intermediate point is safe even at a cell with all old incoming edges. Use the full palette on the new part. The formal proof uses `assignment_sufficient`, retaining all old vertices, so arbitrary auxiliary colours are preserved.

### Exact decisions

Apply the [disjoint-pair draft](PALETTE_CAPACITY.md). With a single common colour the projection is injective on rows because the deleted hit bit is fixed to one and the other two membership bits determine the missing one. Demand bounds pull back unchanged. With two or three common colours check the following.

* No hit may mention an absent colour. A common colour with a row hitting every present colour must occur. In the two-common case the two-step intermediate point above gives this row when the third colour is present.
* Exclude the case where the exceptional class is exactly the set of vertices missing it.

These necessary tests are sufficient for freeness in the multiple-common case. Make as many vertices of each row as demanded, with arrows to all vertices of the indicated colours. The profile assignments just described use only the checked row conditions, and therefore apply to this frame. The same profile argument gives a positive image with the prescribed demands.

For general masks choose a bijection from the distinct memberships to the used colours. A partition hit list maps to a union of memberships. If several rows coalesce under this map, their capacities add, taking the sum as unbounded if any summand is unbounded. Indeed distribute a demand among the preimages, giving every preimage at least one position. Excess points are allowed. Conversely every assignment refines to such a partition by using its own membership classes. Taking the union of the possible capacity lists is therefore exact. See [the implementation](../experiments/joint_hits.py).

## 2. The simultaneous-hit criterion

Suppose all hit masks are $0$ or $J$. We identify masks with sets. A **silent** point has hit 0 and a **visible** point has hit $J$ when $J\ne0$. Let
$$
 \mathcal P=\{M\ne0:(M,0)\text{ occurs}\},\qquad
 \mathcal Q=\{M\ne0:(M,J)\text{ occurs}\}.
$$
The exterior rows, of membership zero, are $O_0=(0,0)$ and $O_J=(0,J)$. Apply the first applicable line.

1. If $J=0$ or every vertex has hit $J$, the support is free.
2. If $O_J$ is absent, the answer is zero.
3. If $\bigcup\mathcal Q=J$, the support is free.
4. If $O_0$ is absent, the answer is zero.
5. If $\mathcal Q$ is empty, the answer is positive precisely when the sum of demands for $M\in\mathcal P$ with $M\ne J$ is at most one.
6. Put $B=J\setminus\bigcup\mathcal Q$. If any mask in $\mathcal P$ omits a bit of $B$, the answer is zero.
7. Otherwise write $F$ for the demand on $O_0$. Compute
$$
 \rho=\min\left\{\sum_{N\in\mathcal Q}q_N:
  p_M,q_N\ge0,\qquad \sum_{M\in\mathcal P}p_M=1,\qquad
  \sum_{M\ni i}p_M+\sum_{N\ni i}q_N\ge1\ \ (i\in J)\right\}.
$$
Here $M$ ranges over $\mathcal P$ and $N$ over $\mathcal Q$. The answer is positive **if and only if**
$$
                       \rho\le 2^{-F}.
$$
All other demands can be arbitrary fixed positive integers. In particular equality is included. The program uses exact rational arithmetic. The minimum is attained since a feasible point exists and any finite upper bound on the objective restricts the relevant feasible set to a compact set. A rational optimal vertex exists. If $J\in\mathcal P$ the optimum is zero. Otherwise summing deficits gives $\rho\ge 1/|J|$.

### Elementary cases

For line 1 take a complete reflexive frame with enough representatives. Such a frame is almost surely an image by splitting the sample into a fixed number of nearly equal parts, each hit from every vertex with high probability. For line 2 take a silent vertex and a vertex of nonzero membership. On a two-step path between them the middle vertex has membership zero and a nonempty hit. This works simultaneously for all assignments under two-step reachability.

For line 3 make one vertex per demanded copy with all allowed arrows, namely arrows to every vertex whose membership is contained in the source hit mask. This has exactly the required hits. For the profile construction choose $L=J$. Row $O_J$ is a safe label for every new cell. The visible memberships supply all seed bits. Hence all demands transfer.

In the remaining lines $B$ is nonempty and there is a silent active vertex, where active means nonzero membership. Choose a bit of $B$ with carrier set $P$. All of $P$ is silent. Let $T$ be the set of silent vertices. These are exactly the rows missing $P$. If no $O_0$ exists, all of $T$ is active and $P\subseteq T$. Every point of $T$ misses $T$, and every point outside hits $P$. Thus $T$ is a kernel, negligible by [the length-one cycle theorem](../RandomKripke/MissedCycleLimit.lean).

If $\mathcal Q$ is empty the active union is independent. The [independent-union criterion](INDEPENDENT_TESTS.md) applies at the level of individual required copies. Since both exterior hits are required, each singleton of proper nonempty membership yields an omitted subset. Two such points are negligible. Conversely with no such point there is no omission, and with exactly one the only omitted subset is its singleton. There must then be a full membership as the total union is $J$. This is a nonempty proper omission, giving the image. For a direct exclusion at size $k$ of the active set, choose two such points. The independent square costs $2^{-k^2}$, and each outside row must avoid the two specified singleton words. The resulting bound is $\binom nk k^2 2^{-k^2}(1-2^{1-k})^{n-k}$. Putting $\lambda=n2^{-k}$ gives a summable bound $C k^2 2^{-k}$ by the Poisson mass at mean $2\lambda$, with each fixed term tending to zero.

### Two additional points

For line 6 choose $P$ using a bit of $B$ omitted by some silent active vertex $u$. Take $v$ of a visible active type. These are distinct points outside $P$. The whole square of $P$ is empty, $P$ sends nothing to $u,v$ and $u$ sends nothing to $P$. Outside these vertices a row missing $P$ must miss both $u$ and $v$. For $k=|P|$ the first moment is bounded by
$$
 \binom nk n^2\,2^{-k^2-3k}
                 (1-\tfrac34\,2^{-k})^{n-k-2}.
$$
For $\lambda=n2^{-k}$ this is at most $C2^{-k}\lambda^{k+2}\exp(-3\lambda/4)/k!$, bounded by $C'(k+2)^2(2/3)^k$. Sum by dominated convergence. The argument is a version of [the two-mark estimate](COLOUR_CAPACITY.md#3-the-remaining-covered-cases). There are only finitely many bits to consider.

## 3. Why the budget is $2^{-F}$

We are now in line 7. Every silent active point carries all of $B$. Thus the set $P$ carrying any chosen bit of $B$ is exactly the set of silent active points. Write
$$
  k=|P|,\quad f=|O_0|\ge F,\quad T=P\cup O_0,\quad s=k+f,\quad
  W=\{v\notin T:\text{ no vertex in }T\text{ sends an edge to }v\}.
$$
Every visible active point belongs to $W$, because every silent point misses every active point. The proof needs bounds uniform in $P,T$. Conditioning on a witness picked after examining the graph would not justify the binomial estimates below.

### Upper bound

Put $L=\log_2 n$, $\lambda=n2^{-k}$, and write $B(n,p;s)$ for the binomial mass. The expected number of choices of $P\subset T$ of these sizes such that precisely $T$ misses $P$ is
$$
 \binom{s}k B(n,2^{-k};s).
$$
Indeed choose $T$ and then $P$ inside it. The test exposes only columns of $P$. For a fixed choice passing this test,
$$
              |W|\ \sim\ \operatorname{Bin}(n-s,2^{-s})
$$
by exposing disjoint columns outside $T$. Its mean is at most $\lambda 2^{-f}$. We give the uniform estimates, adapting [the incoming-column argument](PALETTE_CAPACITY.md#5-the-four-cases-with-a-dense-hit-pattern).

Suppose $\rho>2^{-F}$. In particular $J\notin\mathcal P$. Let $Y$ denote all visible active vertices. We can impose the following conditions outside events of probability tending to zero.

* $k\le L+\sqrt L+1$ by the first moment for an independent square of size $\lceil L+\sqrt L\rceil$.
* $s\le20L$. For $s>20L$ multiply the first count by $n2^{-s}$, since $W$ must be nonempty. Use $\binom{s}k\le 2^{sH_2(3/20)}$ with binary entropy $H_2(3/20)<0.61$. The resulting geometric tail vanishes after summing over $k$.
* $|k-L|\le 4\log_2 L$. For smaller $k$ the first binomial has mean at least $L^4$ and its lower tail dominates $2^s$. For larger $k$ its mean is at most $L^{-4}$ and $s\ge k\ge L$, so the upper tail does the same.
* Each bit of $J$ has at least $L-4\log_2 L$ suppliers. Otherwise some set of at most that many vertices is missed by at most $20L$ rows. A uniform lower tail with mean at least $L^4$ beats $\exp(O(L^2))$ choices. All rows outside $T$ must hit every bit.

Consequently $|Y|\ge\eta L$ for some fixed $\eta>0$. Indeed every one of the $k$ silent active vertices omits at least one bit. Counting suppliers with multiplicity across all $|J|$ bits gives
$$
 |J|(L-4\log_2 L)\le (|J|-1)k+|J|\cdot |Y|.
$$
For $f>\sqrt L$ the conditional upper tail for $|W|\ge\eta L$ with mean at most $L^4 2^{-\sqrt L}$ is $\exp(-\Omega(L^{3/2}))$, enough even after the factor $2^s$ and a sum over the polynomially many sizes.

It follows that $f\le\sqrt L$, $s=L+o(L)$ and $\binom{s}k=2^{o(L)}$. For any fixed $\epsilon>0$ the first mass excludes $\lambda>(1+\epsilon)L$ at exponential cost. The conditional upper tail then excludes
$$
     |W| > \big((1+\epsilon)2^{-F}+\epsilon\big)L
$$
at exponential cost as well. All of these statements concern every successful choice simultaneously, since the tail bounds were multiplied by the expected initial counts.

Now divide the silent and visible active mask counts by $k$. The silent weights sum to one. The visible weights sum to at most $2^{-F}+o(1)$, and the supplier bounds give every covering inequality up to $o(1)$. Formally, if realizations persisted along a subsequence, choose increasing sizes satisfying the bounds for $\epsilon$ decreasing to zero, then take a convergent subsequence in this fixed finite-dimensional bounded space. The limit would be feasible with objective at most $2^{-F}$. This contradicts the strict violation.

## 4. Realizing the budget, including equality

Take $f=F$ fixed, $b=2^{-f}$ and $n=k2^k$ for integers $k\to\infty$. Start with independent $P$ of size $k$ and exactly $f$ outside points missing $P$, denoted by $E$ and assigned row $O_0$. The expected count is
$$
 \binom nk 2^{-k^2} B(n-k,2^{-k};f)
         \sim \frac{k^f}{f!\sqrt{2\pi k}} .
$$
It diverges and concentrates by [the fixed exterior layer second moment](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions). We will complete a **specified** successful candidate, conditional on the identities in $P,E$. This gives a positive probability of at least one completion by the second moment argument at the end of this section.

Let $T=P\cup E$ and expose the incoming test defining $W$. The conditional mean of $|W|$ is $bk+o(1)$ and its variance is asymptotic to $bk$. For any fixed $C>0$ the event
$$
          bk+C\sqrt k \le |W|\le bk+2C\sqrt k                    \tag{2}
$$
has probability bounded away from zero by the binomial normal limit. Use **all** of $W$ as visible active points. All remaining points $V$ are exterior, assigned $O_J$. We need the extra order $\sqrt k$ points in (2) when the fractional constraints are tight.

### Labelling with slack

Choose feasible $p,q$ with $\sum q_N\le b$ and increase some $q_N$ so equality holds. Write $a=|\mathcal P|$, $d'=|\mathcal Q|$. Independently label the $k$ points of $P$ with probabilities giving expected counts
$$
               (k-a\sqrt k)p_M+\sqrt k \quad(M\in\mathcal P).
$$
Independently label the $w=|W|$ points of $W$ with probabilities giving expected counts
$$
                kq_N+(w-bk)/d' \quad(N\in\mathcal Q).
$$
The expectations sum to the required group sizes. They also supply at least order $\sqrt k$ occurrences of every demanded membership. For any bit carried in $\mathcal Q$ the expected number of suppliers is at least
$$
               k+(C/d'-a)\sqrt k .
$$
The variance is at most $k+w\le 2k$ for large $k$. Choose $C$ so large that Chebyshev's inequality and a union bound give, with conditional probability at least $3/4$, at least $k+\sqrt k$ suppliers of each such bit. Every other bit is carried by every member of $P$. The distinction is essential since the exterior test already forces a hit on $P$.

Split $P$ and $W$ by these memberships, their outgoing bits to the individual points of $E$, and independent uniform labels from a fixed finite set large enough for all demands. Columns of $E$ are fresh. Each resulting cell has mean at least $c_0\sqrt k$ for a fixed $c_0>0$, so all cells simultaneously have size at least $c_0\sqrt k/2$ with high probability. Keep $E$ as singleton points. Within each of $P,W$, any fixed nonempty proper selection of cells has a binomial count with variance $\Omega(\sqrt k)$ before the counts are revealed. The two splittings are independent given the initial sets. This observation will also control near-threshold sums.

### Checking the arrows

Every row of $T$ misses $P$ and $W$ by construction. All points outside $T$ are conditioned to hit $P$. Their arrows towards $W$ are fresh, since the incoming test used sources only in $T$. In particular all rows in $W$ hit every cell of $P,W$ with high probability by the lower size bounds and a union bound over $O(k)$ rows. Bits to $E$ have already been recorded on these groups. For a row in $V$, conditional on hitting $P$, the miss probability on a supplier set of size at least $k+\sqrt k$ is at most $2^{-k-\sqrt k}/(1-2^{-k})$. The supplier sets can be fixed before exposing these rows. Since $n=k2^k$, all $V$ rows hit every required bit with high probability. This step does not impose any requirement on hits *from* $T$ into $V$.

Classify $V$ by exact hits on the active pieces and on the singletons $E$. Only lists hitting at least one $P$ piece are permitted. For total missed size $M$ the conditional probability of a list is within fixed factors of $2^{-M}$. If a nonempty proper selection from either $P$ or $W$ is missed, condition on the other split. The binomial maximum atom estimate gives probability $O(k^{-1/4}\log k)$ of $M$ lying within $8\log_2 k$ of $\log_2 n$. With no partial selection all of $P$ must be hit piece by piece, and $M\le w+f\le k/2+O(\sqrt k)$. These estimates precede conditioning on the supplier event of probability at least $3/4$. The number of lists is fixed, so the separation still holds jointly with that event at probability bounded below.

Consequently, by binomial tails and Markov's inequality, each $V$ class is either absent or larger than $k^3$ with high probability. The class hitting everything is abundant. Split it further for any fixed $O_J$ demand. We check all arrows to these final pieces.

* From outside $T$, columns into $V$ are fresh. Every such row hits every final piece with high probability.
* From $T$, each column of $V$ is independently conditioned to be nonzero on $T$. Each individual bit then has probability at least $1/2$ of being one. The classification of $V$ used only the outgoing bits of its rows towards $T\cup W$. It has not inspected these conditioned columns further. Thus every row of $T$ hits every final piece with high probability too.

All estimates with high probability can be intersected before selecting a completion. In particular no arbitrary chosen successful core was assumed to have a typical conditional distribution. The resulting partition has constant memberships on pieces and identical sets of successor pieces for points of the same piece. Mapping onto the pieces is a surjective bounded morphism.

The expected number of completed candidates is at least a fixed positive fraction of the initial mean, and its second moment is at most the initial second moment. This is valid also with the auxiliary random labels, using one labelling per candidate. Cauchy–Schwarz gives a probability bounded below for existence. Only finitely many target frames and membership assignments are possible at the given demands, so some fixed one has positive limsup. This proves sufficiency.

## 5. An exact hierarchy of finite bounds

Fix a simultaneous-hit support which is positive at one copy of every row and has $O_0$ present. Its **exterior silent bound** is the largest demand possible on $O_0$ when all other demands are one, or infinity when unbounded. Whenever this bound is a finite integer $t\ge1$, the number of nonempty tests must be at least
$$
                           2^t+1 .
$$
This is sharp for each $t$. The assertion is about this particular row under the simultaneous-hit restriction.

Indeed only line 7 can give a positive finite bound on $O_0$. We have $B\ne\varnothing$, $J\notin\mathcal P$ and every silent active mask contains $B$. Put $A=J\setminus B$. Summing the covering inequalities over $A$ gives
$$
        1\le \sum_{M\in\mathcal P}p_M |A\setminus M|
          \le \sum_{N\in\mathcal Q} q_N |N\cap A|
          \le |A| \sum_{N\in\mathcal Q} q_N .
$$
Thus $1/|A|\le\rho\le 2^{-t}$ and $|J|\ge 1+|A|\ge 1+2^t$.

Conversely take one distinguished bit and $r\ge2$ other bits $A$. Use both exterior rows, the silent memberships $J\setminus\{i\}$ for all $i\in A$, and just one visible active membership $A$. The minimum is $1/r$, attained by uniform silent weights $1/r$ and visible weight $1/r$. The exact bound on $O_0$ is $\lfloor\log_2 r\rfloor$. In particular $r=2^t$ attains equality above. At the smallest possible number $2^t+1$ of nonempty tests, equality throughout the displayed inequalities forces the visible mask $A$ and every silent mask $J\setminus\{i\}$ to occur. Additional masks can have zero weight at the optimum. The square-root reserve in Section 4 realizes their fixed demands too.

For three bits $a,b,c$, the smallest example has five records.

| Membership | Hit |
|---|---|
| none | none |
| none | $abc$ |
| $ab$ | none |
| $ac$ | none |
| $bc$ | $abc$ |

At one copy each this occurs on a positive image. Requiring two distinct points of the first row makes realization negligible. In contrast, for every finite $t$ the preceding family has an example allowing $t$ such points and excluding $t+1$. A single numerical cutoff on demands independent of the number of tests cannot preserve this classification. This does not obstruct the finite model property, which treats each formula separately.

## 6. Logical consequences and computation

For either restriction, exact decisions at arbitrary fixed demands give transfer of auxiliary colours. Demand one copy for each distinct colour present on each row. For each colour bound there are only finitely many possibilities for these demands. Discard the union of the negligible events, then use the positive image for the actual demands and reuse an old colour of the same row on surplus points. This gives exact agreement of the coloured rows.

For the simultaneous-hit restriction let $T_i$ denote the operands. The guard says at every point, for every $i,j$,
$$
       (\Diamond T_i\land\neg U\neg T_j)\ \longrightarrow\ \Diamond T_j.
$$
The [Lean proof](../RandomKripke/ThreePatterns.lean) identifies this guard with the semantic condition and proves the finite counterframe implication `joint_guard_fmp` given the corresponding coloured transfer premise. For the three-pattern restriction, membership in each exact Boolean pattern is expressed by a conjunction of signed operands. The guard forbids the simultaneous global occurrence of any four distinct patterns. For a three-colour partition use the universal requirement that exactly one operand holds at each point. These guards use no new local operands. All occurrences of diamonds inside operands must also use listed operands.

Under any of these guards, if the guarded implication is outside the almost sure logic there is a finite counterframe validating the entire logic. The decision algorithm is the [two-test Boolean search](PAIR_CAPACITY.md#6-from-arbitrary-demands-to-the-logic) using the restricted lists of admissible row counts, with one membership and hit bit per listed operand. The output for a failure is a labelled row certificate, not a graph. The fixed finite decision argument works for any given finite number of tests. Enumerating potential supports grows rapidly. The implemented formula search covers one through three tests, and the row solver for simultaneous hits and up to three memberships accepts masks of arbitrary finite width.

### Three named tests

The [audit](../experiments/joint_hits.py) and [counts](../experiments/results/joint_hits.json) give the following proposed census. Domains overlap and must not be added. Counts are ordered. Each universe includes inconsistent tables subject only to its stated syntactic condition. A limited support is positive at unit demands but excludes some larger demands.

| Universe | Zero | Free | Limited |
|---|---:|---:|---:|
| $H\in\{0,J\}$, with $J$ the union of memberships | 37,068 | 28,429 | 36 |
| Membership is one of three singleton colours | 16,772,279 | 4,798 | 138 |
| At most three distinct membership masks | 930,337,839 | 40,863 | 1,038 |

There are $2^{24}-1$ nonempty partition supports before removing impossible ones. Generate only those with a common colour by naming the first such colour, leaving at most twelve possible rows. To count the last universe choose $k$ out of eight memberships and a nonempty subset of the eight possible hits per membership. This gives $\sum_{k=1}^3\binom8k255^k$. Generate the positive supports by relabelling the partition cases, coalescing duplicates before subtracting from the total. The zero counts include these subtractions. No exhaustive loop over hundreds of millions of excluded tables is needed.

Among the 36 limited simultaneous-hit tables, 12 have a single proper omission. The other 24 have $\rho=1/2$ and are exactly the smallest three-bit family in Section 5 with optional additional masks. There are three choices of the distinguished bit. One may add its singleton to the silent masks and either or both of the other singletons to the visible masks. These are the $3\cdot 2^3$ possibilities.

### Reproduction

Run from the repository root or extracted review directory. Python 3.11 or newer is sufficient for the finite checks. The first command also uses Lean 4.36.0.

```sh
python experiments/verify_joint_hits.py --replay
python experiments/joint_hits.py
python experiments/joint_hits.py --rows joint '[[0,0,1],[0,7,1],[3,0,1],[5,0,1],[6,7,1]]'
python experiments/joint_hits.py --rows joint '[[0,0,2],[0,7,1],[3,0,1],[5,0,1],[6,7,1]]'
python experiments/joint_hits.py --query palette '{"tests":["p","q","r"],"formula":["not",["and","p","q"]]}'
```

Modes are `joint`, `palette` and `patterns` in table order. Row inputs give membership, hit, demand triples. The two joint examples differ only at the first demand and give positive and zero respectively. The palette example tests a consequence of the partition guard. Formula syntax uses nonempty string atoms and prefix arrays `dia`, `U`, `not`, `and`, `or`. The specified guard is implicit in `--query`.

The checks compare all 11,520 projections deleting a present common colour, all 253 two-test simultaneous-hit tables and all 14,910 two-test supports with at most three memberships against the earlier solver. They verify agreement on all 339 positive three-test supports in both the simultaneous-hit and three-membership domains. The test of the incoming distribution in Section 3 uses every labelled directed frame of order four. The rational optimizer enumerates basic solutions after removing dominated masks, with an exact shortcut for the family attaining the lower bound. It is intended for small mask families. Finite checks do not verify asymptotic estimates.
