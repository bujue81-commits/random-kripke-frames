# Two disjoint reserves without full-hit representatives

**Hand proof for independent review.** In the core and mark setting we classify all supports with two mutually exclusive reserve tests. We remove the assumption in [Partial internal hits](RESERVE_INTERNAL.md) that each reserve membership must have a representative seeing both reserves. The argument uses a second moment inside a successful placement, followed by a second moment over placements. Section 7 gives an exact minimum of 17 for a particular counterframe. The [companion note](RESERVE_MINIMA.md) extends the minimum-order argument to six tables. The probabilistic parts, including all six minima, still need review. The unrestricted finite model property is open.

## 1. Statement

Each ordered pair, loops included, is independently an edge with probability $1/2$. The four nonempty tests $A,B,C,D$ are mutually exclusive. A row records membership and the union of memberships hit by outgoing edges. Require precisely the listed rows, with any fixed positive lower demands. Points with a membership are internal, the others exterior.

| Membership | Form of the hits |
|---|---|
| Core $A$, mark $B$, or one of $C,D$ | A subset of $\{C,D\}$ |
| None | $A$, optional $B$, and a subset of $\{C,D\}$ |

Write $CD$ for the full reserve hit, $0$ for the empty one, and $F_I$ for the set of mark bits at exterior reserve hit $I$. In particular $F_0$ and $F_D$ may each be any subset of $\{0,1\}$ before applying the criterion. A positive image is a **fixed** finite frame onto which the random frame admits a surjective bounded morphism with positive upper limiting probability.

**Claim.** The following test is equivalent to realization with the prescribed demands on a positive image. On rejection the probability of realization tends to zero. On acceptance the demands on every non-mark row may be increased arbitrarily by fixed amounts.

First require a single mark row with demand one. If both reserve memberships have a full row, use [the previous criterion](RESERVE_INTERNAL.md#1-exact-supports). Otherwise allow exchange of the names $C,D$ and require all of the following.

* Every internal row hits $C$. Memberships $A,C$ each have a full row. The only row at $D$ has hit $C$.
* Both bits occur at each of $C,CD$ in the exterior.
* Say a membership **allows a miss** when it has a row missing $D$. Apply the following table.

| Among $A,C$, which allow a miss? | Further requirements |
|---|---|
| Neither | Reject |
| Both | None |
| Exactly one | $B$ hits $D$. Each of $F_0,F_D$ is either empty or both bits, and $F_0\subseteq F_D$. |

For a fixed orientation the second line gives $2\cdot 4^2=32$ supports. The last line gives $2\cdot3=6$. The two orientations are disjoint because only one reserve membership lacks a full row. This adds 76 to the former 292, giving **368 of 3,456,000** labelled supports with one mark row. The denominator is $15^3\cdot4\cdot256$. This count includes internal hits of zero among the candidates. The mark cap excludes the other mark multiplicities.

## 2. The two scales and necessity

Use $S=A\cup B$. By [the mark capacity bound](../RandomKripke/ReserveSupport.lean) we may take $B=\{x\}$ with probability of error tending to zero uniformly over valuations. Then $S$ is independent, no source hits just $x$ within $S$, and $(S,x)$ is a successful placement. Put $k=|S|$. The set $E$ of points outside $S$ blank on $S$ is precisely $C\cup D$. Write $t=|E|$ and $V$ for the exterior. Given the placement's success and $E$, columns of $E$ and $V$ are fresh. Rows of $V$ have independent nonzero uniform words to $A$ and independent fair bits to $x$.

The [uniform common-successor argument](RESERVE_INTERNAL.md#2-uniform-exclusion) at the full hit uses no assumption about full representatives. It gives a full core row and a safe reserve membership with a full row whose attribute is hit by all internal sources. In the disjoint case, safety for this membership $C$ means both exterior bits at $C,CD$. Thus if one membership lacks a full row it must be the other one, $D$, and its points see only $C$. In particular $D$ is independent. If neither $A$ nor $C$ allows a miss, at most $x$ outside $D$ among the internal sources misses $D$. This is excluded by [the independent subset estimate](RESERVE_INTERNAL.md#8-an-obstruction-from-an-independent-reserve-subset).

Suppose now that **exactly one** of $A,C$ allows a miss. There are two possible requirements on the independent set $D\subset E$.

* In the **kernel case** every member of $E\setminus D$ hits $D$. Thus $D$ is a kernel in the directed graph on $E$.
* In the **core case** every member of $A$ hits $D$.

Use just the indicated requirement and independence for the moment. Let $N_\ell$ count such sets of size $\ell$, conditional on the success and identity of $E$. Put $p=2^{-\ell}$. Its conditional mean is
$$
 \nu_\ell(t)=\binom t\ell p^\ell(1-p)^m,\qquad
 m=\begin{cases}t-\ell&\text{kernel},\\ k-1&\text{core}.\end{cases}                 \tag{1}
$$
In the first case this is a binomial point probability. The second has comparable estimates near the relevant sizes.

### Uniform bounds

The [placement estimates](RESERVE_MASKS.md#2-uniform-necessity) allow restriction to constantly many $k$, total placement mean $O(\sqrt k)$ and mean $O(1)$ per $(k,t)$. We may further require
$$
 |n2^{-k}-k|\le \sqrt k\log_2 k,\qquad |t-k|\le 3\sqrt k\log_2 k.                 \tag{2}
$$
Indeed the Stirling rate for the first mean in a fixed neighbourhood of its maximum gives $O(\sqrt k)\exp(-\Omega((\log k)^2))$ outside the first window. The conditional blank count is binomial of mean $(n-k)/(2^k-1)$ and variance $O(k)$ there inside the window. A binomial tail gives the second restriction after summation.

Write $L=\log_2 k$. Sizes $\ell<0.9L$ contribute less than any inverse polynomial even after summation, since $(1-p)^m\le\exp(-\Omega(k^{0.1}))$ and $\binom t\ell\le(2k)^\ell$. For $\ell>1.01L$ use independence alone and sum $(2k2^{-\ell})^\ell$. The same negligible bound holds. On the remaining interval, uniformly in (2),
$$
 \nu_\ell(t)=(1+o(1))\Pr(\operatorname{Bin}(k,2^{-\ell})=\ell),\qquad
 \sum_{\ell}\ \sup_{t\text{ in (2)}}\nu_\ell(t)=O(L^{-1/2}).                    \tag{3}
$$
For the comparison the log ratio of the two binomial coefficients is $O(\ell |t-k|/k)$ and the difference in the avoidance exponents costs $O((|t-k|+\ell+1)p)$. For summation there are at most constantly many $\ell$ with $k2^{-\ell}/\ell$ between $1/2$ and 2, since this ratio at least halves per step. There the maximum binomial atom is $O(L^{-1/2})$ by Stirling. At the other retained sizes the point mass is $\exp(-\Omega(L))$ by binomial tails.

The mark missing $D$ costs an independent $p\le k^{-0.9}$ on the retained sizes. This beats the total placement mean. Now consider the two exterior hits missing $C$. The mean numbers of rows **per bit**, given the candidate $D$ and the preceding placement data, are
$$
 \lambda_0=|V|2^{-t-1},\qquad \lambda_D=|V|(2^\ell-1)2^{-t-1}.
$$
Having just one specified bit at a hit of per-bit mean $\lambda$ costs at most $\min(\lambda,e^{-\lambda})$, by requiring one bit present and the other absent. For fixed $\ell$ the sum of this bound over $t$ is $O(1)$, since $|V|\sim n$ and the scales halve up to a bounded factor. A nonempty $F_0$ with empty $F_D$ similarly costs at most $\min(2\lambda_0,e^{-2\lambda_0})$. These rows are independent of the tests counted in (1), which use only internal sources. Multiply the bounded sum over $t$ by the per-pair placement bound and sum the suprema in (3). The error is $o(1)$. A single exterior bit could have occurred at a critical size for a fixed placement. The extra factor in (3) is what excludes it across all placements.

This proves the new exclusions. Realization and lower demands pull back along surjective bounded morphisms, so the exclusions hold on every positive image.

## 3. Both memberships allow misses

Here we can use exactly $b$ individual $D$ vertices, where $b$ bounds all non-mark demands. We give details because this case also allows single exterior bits. Take $k=2^h$, $n=k2^k$, $t=k+h+b$. Given the placement and $E$, take its first $b$ points as $D$ and put $C=E\setminus D$. Require all edges within $D$ absent and prescribe the word from $x$ to $D$ to be all ones or all zeros according to its row. This costs a fixed positive factor.

Order by label the exterior points missing $C$. Require exactly $b$ per listed exterior row missing $C$, in a fixed order. Call the list $W$, of length $r$ possibly zero. The total count before prescribing bits is binomial with parameters $|V|,1/n$, so each fixed count has limiting probability $e^{-1}/r!$. Prescribe the mark and the word to $D$ for each member of $W$, using all ones for hit $D$ and zeros otherwise. Require $x,D,W$ to see every member of $W$. All of these bits are fresh.

Use $s=b2^{r+b}$ pieces each of $A,C$. Split by the outgoing word on $W,D$ and an independent uniform label among $b$ choices. Both kinds of pieces see all $C$ pieces and have the indicated word. Points of $D$ see all $C$ pieces, and $x$ sees all $C$ pieces as well. No internal source hits $S$. Each $W$ point sees all $A$ pieces. These high probability requirements use fresh edges or uniform nonzero core words. Both allowed hits of $A,C$ have at least $b$ copies.

Use the [critical partition argument](RESERVE_MASKS.md#5-the-empty-union-occurs-keep-bounded-suppliers) with these $s$ cells. The two size vectors are independent multinomials. Restrict the $A$ deviations from their equal means to $\pm\sqrt k$ and all but one $C$ deviations to $[-4s\sqrt k,-3s\sqrt k]$, at fixed positive cost by the central limit theorem. The remaining exterior rows hit both $A,C$. Keep their signatures with fewer than $s$ total misses among these pieces, and at exactly $s$ keep the mixed lists leaving the distinguished $C$ piece visible. The bits on $x,W,D$ are arbitrary. The total missed mass of a possible signature is at most $k-\sqrt k$ if retained or at least $k+\sqrt k$ otherwise, for all large $k$. Each retained class supplies $b$ parts of size at least $k^3$ and no other signature occurs with high probability. Every source hits every such part by fresh columns. This gives a fixed target including both bits at each of $C,CD$. The [specified-count second moment](RESERVE_SUPPORT.md#a-specified-blank-count) applies with the fixed shift $b$ as in the linked construction, giving positive upper limit.

## 4. Exactly one membership allows misses

Take growing integers $\ell$ and set $k=\ell 2^\ell$, $n=k2^k$. Use one of three windows. Here $b$ is again a common positive upper bound on non-mark demands.

| Window | $(F_0,F_D)$, with $*$ denoting both bits | Range for $t$ |
|---|---|---|
| Upper | $(\varnothing,\varnothing)$ | $k+\sqrt k\le t\le k+2\sqrt k$ |
| Middle | $(\varnothing,*)$ | $\log_2 n+\ell/(4b)\le t\le\log_2 n+\ell/(3b)$ |
| Lower | $(*,*)$ | $k-2\sqrt k\le t\le k-\sqrt k$ |

For a specified success in any of these windows with $E$ fixed, (1) gives $\nu_\ell(t)\sim (2\pi\ell)^{-1/2}$ by (3) and Stirling at the mean. We need existence at this order, including further restrictions on the partition.

### Overlaps inside a placement

Two $\ell$-sets in $E$ have intersection $j$ and difference $d=\ell-j$. Write $q=2^\ell$, $h=2^d$, $O=qh-2h+1$. In the kernel case put $z=t-\ell-d$, and in the core case put $z=k-1$. Count only the union of the two sets as sources together with the $z$ additional sources required to hit both sets. Write $M=\ell+d+z$. If $P$ is the probability for the first set alone and $J$ for both sets, then
$$
 P=\frac{a^d(q-1)^z}{q^M},\qquad
 J=\frac{e^{2d}O^z}{(qh)^M},
 \qquad
 (a,e)=
 \begin{cases}
  (q-1,h-1)&\text{kernel},\\
  (q,h)&\text{core}.
 \end{cases}                                                        \tag{4}
$$
Shared sources are blank on both sets. Each exclusive source misses its own set and in the kernel case must also hit the other. The $z$ rows must hit both, with $O$ words by inclusion-exclusion. The single probability counts the $d$ points of the other set outside the first, which explains $a$.

The [integer inequalities](../RandomKripke/KernelOverlap.lean) give
$$
 J\le \frac P{(2^j(q-1))^d},\qquad
 J\le 4\,2^{j^2}P^2\quad (j\le\ell/2).
$$
For the second estimate $4\ell+2\le q$, $16\ell\le h$, $z\le 2\ell q$ eventually. The first follows by $O\le h(q-1)$. For the second, the avoidance factors cost a bounded ratio since $qO\le h(q-1)^2+q$ and $z/(hq)=o(1)$.

For $1\le j\le\ell/2$ the fraction of second choices is at most $(\ell^2/t)^j$, so the sum contributes $o(\nu_\ell^2)$ by a geometric bound with base $\ell^2 2^{\ell/2}/t$. At $j=0$ the two events are independent on disjoint columns. For $\ell/2<j<\ell$ at most $(\ell t)^d$ choices per first set give a geometric bound with base $\ell t/(2^{\ell/2}(q-1))=o(1)$, relative to $\nu_\ell$. Including the diagonal gives
$$
 \mathbb E[N_\ell^2]\le (1+o(1))\nu_\ell+\nu_\ell^2.                   \tag{5}
$$

### Restrictions used for completion

For one specified successful inner set, write $C=E\setminus D$. Require $x$ to hit all of $b$ nearly equal pieces of $D$ in label order. Let $U$ be the sources missing $D$ in the one membership allowing misses, either $A$ or $C$. Their count is binomial with parameters $k-1$ or $t-\ell$ and $2^{-\ell}$, of mean $\ell+o(1)$ and variance asymptotic to $\ell$. Require
$$
              \ell+\sqrt\ell\le |U|\le\ell+2\sqrt\ell.                \tag{6}
$$
The extra tests have conditional probability bounded away from zero. They inspect only internal sources and columns of $E$. They are made for a specified $D$, without assuming a law for a first successful set.

By (5), the probability of at least one such restricted set is $\Theta(1/\sqrt\ell)$, using Cauchy–Schwarz for the lower bound. The same lower bound holds for existence with any further completion of uniformly positive conditional probability per specified set. Indeed the completed count has mean at least a constant times $\nu_\ell$, and its square is bounded by $N_\ell^2$. If auxiliary labels are needed one may sample them independently for every candidate, or count candidates admitting some successful labelling.

## 5. Completing the partition for arbitrary fixed demands

Work with a specified outer placement, $E$, inner set $D$ and set $U$ satisfying the restrictions in Section 4. We give the details of the growing classes because restricting the construction to one point per row would not suffice to transfer arbitrary valuations.

### Internal points

Write $A_1=A\setminus U$ and $C_1=C\setminus U$, so both have size $k+O(\sqrt k)$ and every point of both hits $D$. Use $b$ nearly equal pieces of $U$ and the $b$ pieces of $D$ already chosen. Call them small pieces. Keep $x$ alone. All internal sources miss all of $S$. When $U\subset C$, require $x,D,U$ to hit all pieces of $U$. These sources number $O(\ell)$ and the columns of $U$ are fresh, so this costs $o(1)$ in failure probability. When $U\subset A$, all these hits are forbidden automatically.

Split each of $A_1,C_1$ by the nonempty set of $D$ pieces hit, and **also** by the hits on the $U$ pieces when $U\subset C$. Give each point an independent uniform label in a set of size $b$ and include it in the split. The words on $D$ are independent uniform nonzero words after fixing $U$. The additional bits on $U\subset C$ are fresh. In particular the two size vectors are independent multinomials.

Let $i\ge1$ be the number of $D$ pieces hit and $j$ the number of $U$ pieces missed, setting $j=0$ when $U\subset A$. The mean size of a specified cell, including its label, is within fixed factors of
$$
       k\,2^{-\ell+i\ell/b-j|U|/b}
       =\ell\,2^{(i-j)\ell/b-j(|U|-\ell)/b}.                          \tag{7}
$$
The cost of each required hit is bounded below by a positive constant. The unequal rounding of the small pieces changes the exponent by $O_b(1)$. When $i=j$, (6) makes the mean tend to zero because $j\ge1$. When $i<j$ it tends to zero even faster. Every $i>j$ gives a mean at least $k^\delta$ for some fixed $\delta>0$, which may be decreased finitely many times below. Thus with high probability all cells with $i\le j$ are absent and all remaining cells have at least $k^\delta$ points. In particular the all-hit cells supply the required copies. This split accounts for the fact that a typical regular source can miss individual pieces of $U\subset C$ when $b>1$.

Every internal source hits every resulting $C_1$ piece with high probability, by a union bound using the fresh columns of $C_1$. Within each internal piece all required successor pieces among the internal points now agree. There are $b$ pieces of $D$ and $U$, so both partial rows meet the demand.

### Exterior rows requiring a separate split

The following two families consist of rows selected by their outgoing edges into the internal set. No column in $V$ is used yet. Assign rows in each family independent labels in a set of size $b$, as above.

1. If $U\subset A$, let $R_A$ consist of rows of $V$ missing $A_1$. Every such row hits a nonempty set of pieces of $U$. Split by exactly these hits, hits of $D$ pieces, the mark bit and label. If the total sizes hit in the two small groups are $u_*,d_*$, the mean of the cell is within fixed factors of
   $$
                      k\,2^{u_*-\ell+d_*}=\ell\,2^{u_*+d_*}.
   $$
   Indeed the cost within $A$ is proportional to $2^{-(k-1)+u_*}$ under the nonzero conditioning. Every mean is polynomial in $k$ and at least $k^\delta$ since $u_*\ge |U|/b-O(1)$. The entire family hits all $C_1$ pieces with high probability. If $U\subset C$, take $R_A$ empty since $A=A_1$.
2. **Only in the middle window**, let $R_C$ consist of rows of $V$ hitting $A_1$ and missing $C_1$. Split by hits on $U,D$, mark bit and label. These rows hit all $A_1$ pieces with high probability. For the mean calculation write $t=\log_2 n+\alpha\ell$. Let $i$ count the $D$ pieces hit and $h$ the $U$ pieces hit. The base-two log of the mean is
   $$
     \begin{cases}
        ((i+h-b)/b-\alpha)\ell+O_b(\sqrt\ell) & U\subset A,\\
        ((i+h)/b-\alpha)\ell+O_b(\sqrt\ell) & U\subset C.
     \end{cases}                                                       \tag{8}
   $$
   This follows by subtracting $|C_1|$ and the total missed small size from $\log_2 n$. Hitting $A_1$ costs a bounded factor independent of the small bits under the original fair law, after which the core nonzero constraint is automatic. Because $1/(4b)\le\alpha\le1/(3b)$, each mean tends to zero or is between $k^\delta$ and a fixed polynomial. No surviving cell has exterior hit zero. Both mark bits with hit $D$ occur abundantly by hitting all $D$ pieces, hitting all $U$ pieces for $U\subset A$ and missing all $U$ pieces for $U\subset C$.

Write $R_*=R_A\cup R_C$. The two definitions are disjoint. The claimed high probability hits on the regular pieces follow from the polynomial upper bound on the total size and the lower bound $k^\delta$ on each regular piece. For $R_C$ use the uniform nonzero word on $A_1$. For $R_A$ in the middle window, missing $C_1$ has negligible probability even over the entire family. Markov's inequality and binomial tails give, with high probability, no rows in vanishing cells and at least $k^\delta$ rows in every other cell, decreasing $\delta$ if needed. All internal and $R_*$ sources hit every nonempty $R_*$ cell with high probability by the fresh exterior columns.

### Bulk signatures

The remaining exterior rows hit $A_1$ and, in the middle window, $C_1$. Given the identities and classes in $R_*$, the remaining rows are independent with just those nonzero restrictions on the regular core and reserve words. Classify them by all hits on internal pieces and on $R_*$ cells. For a possible signature let $M$ be the total missed size of these pieces and cells. Its probability is between fixed positive multiples of $2^{-M}$. The product of the probabilities for the requested hits is bounded below because only boundedly many nonempty pieces are involved. We show that with high probability every possible $M$ is outside the interval
$$
              [\log_2 n-8\log_2 k,\ \log_2 n+8\log_2 k].             \tag{9}
$$
The following arguments apply to fixed choices of cells in the lists, and there are only boundedly many lists.

* If a nonempty group of surviving $R_*$ cells is missed, condition on the internal partition **before** exposing exterior classifications. The total size of that group is binomial with polynomial mean at least $k^\delta$ and cell probability $o(1)$. Its largest atom is $O(k^{-\delta/2})$ by Stirling at the mode. All other terms in $M$ are fixed in this conditioning, giving probability $o(1)$ of landing in (9).
* With no such miss, if a proper nonempty selection of surviving $A_1$ pieces is missed, use the same argument on its multinomial total, conditioning on $U,D$ and the $C_1$ split. Both the selection and its complement have expected size at least $k^\delta$, so the variance is $\Omega(k^\delta)$. The corresponding argument works for a proper nonempty selection of $C_1$ pieces. These bounds precede conditioning on the typical cell sizes and on the exterior identities. The desired high probability events are intersected afterwards.
* Otherwise $A_1$ must be fully visible. When $C_1$ is fully visible, $M=O(\ell)$, far below (9). Missing all of $C_1$ is impossible for a middle bulk row. In the upper and lower windows this last choice gives $M=t+O(\ell)$, separated on the $\sqrt k$ scale.

Each signature above (9) is therefore absent with high probability, and each below it has at least $bk^3$ points with high probability. In particular both bits at $C,CD$ have abundant witnesses seeing all regular pieces, all of $R_*$ and the desired small pieces. In the lower window, both bits at $0,D$ have abundant witnesses missing $C_1$ and any part of $C$ in $U$, hitting every regular core and $R_*$ piece, and choosing the indicated hit on $D$. There are no exterior hits missing $C$ in the upper window. This verifies exact support in all three windows.

Split every surviving bulk class into $b$ parts by label order, with sizes differing by at most one. The columns of the bulk points have not entered any classification or any preceding required hit. The conditional chance that any source misses a resulting part is $O_b(n2^{-k^3})$. Thus every source sees all bulk parts. Mapping to the pieces is a surjective bounded morphism, since every point of any given piece has the same set of successor pieces. Their total number is bounded solely in terms of $b$. We will use the finite set of possible resulting frames, without needing one deterministic sign for each comparison in (9).

## 6. Passing from one placement to the random frame

Let $Y$ count successful placements in the selected window, and let $\mu=\mathbb E Y$. The unrestricted mean at $n=k2^k$ is asymptotic to $\sqrt{k/(2\pi)}$. Conditional on a specified success the blank count has mean $k$ and variance asymptotic to $k$. The upper and lower windows each have conditional probability bounded away from zero by the central limit theorem. In the middle window every integer has mass asymptotic to $1/\sqrt{2\pi k}$ by Stirling, since its displacement is $O(\log k)$. Hence $\mu=\Theta(\sqrt k)$ in the outer windows and $\mu=\Theta_b(\ell)$ in the middle. In particular $\mu/\sqrt\ell\to\infty$ in each case.

Let $Z$ count a placement at most once if it has some inner set satisfying Section 4, before testing for completion. Let $Z'$ count placements admitting a completion as in Section 5. From (1), (5) and the uniform lower bound for completion,
$$
              c\mu/\sqrt\ell\le\mathbb E Z'\le\mathbb E Z\le C\mu/\sqrt\ell .
$$
Counting a placement once here is important. A bound with the unrestricted second moment of $Y$ alone would lose a factor of order $\ell$.

We claim $\mathbb E Z^2\le \mathbb E Z+(\mathbb E Z)^2+o(1)$. Distinct placements with intersecting core-and-mark sets have total joint probability $o(1)$, even after discarding the windows and inner requirements, by the [three overlap sums](RESERVE_SUPPORT.md#a-specified-blank-count). For disjoint sets $S,S'$ the successes alone are independent. Given both successes, $E,E'$ are independent, with inclusion probability $1/(2^k-1)$ outside their respective sets. Thus the conditional probability of any intersection between $S\cup E$ and $S'\cup E'$ is at most
$$
           \frac{2k}{2^k-1}+\frac{n}{(2^k-1)^2}.
$$
Multiplying by the square of the unrestricted placement mean, $O(k)$, still gives $o(1)$.

For the remaining pairs, **fix both blank sets first**. The event of a specified success with this exact blank set and some restricted inner witness uses only columns in $S\cup E$. The analogous event uses only the disjoint columns in $S'\cup E'$. Their joint probability is the product. Summing these nonnegative products, dropping the disjointness restriction in the product sum only, gives at most $(\mathbb E Z)^2$. This proves the claim. The completion events themselves need not be independent across placements.

Now $\Pr(Z'>0)\ge(\mathbb E Z')^2/\mathbb E Z^2$ is bounded below by a positive constant. A finite union over the bounded menu of target frames yields at least one fixed positive image. The same argument applies to a specified target whenever the conditional completion to it has uniformly positive probability. This finishes the classification.

## 7. A sharp 17-point example

Take the kernel case in the upper window with unit demands. The exact support consists of nine rows.

| Membership | Hits, one row per entry |
|---|---|
| $A$ | $C$, $CD$ |
| $B$ | $CD$ |
| $C$ | $CD$ |
| $D$ | $C$ |
| Exterior | $AC$, $ABC$, $ACD$, $ABCD$ |

### Attainment

Take $b=1$ in Sections 4–6. The internal pieces in order are $U,A_1,\{x\},C,D$. Here $U$ is exactly the part of $A$ missing $D$. All internal sources hit $C$ and just the middle three pieces as sources hit $D$. There are no other internal edges. Every exterior row sees $C$. Choose any of the three nonempty hit patterns on the two core pieces, either mark bit and either $D$ bit, giving twelve exterior vertices. Every vertex sees all twelve.

To check this particular completion directly, (6) gives
$$
 n2^{-(|A_1|+1+\ell)}=k2^{|U|-\ell}\ge k2^{\sqrt\ell}.
$$
The smallest exterior signature mean is at least a fixed positive multiple of this quantity. It corresponds to hitting $U$ alone within $A$ and missing $D$ with a prescribed mark bit. The $C$ hit costs a factor tending to one. All twelve classes thus exceed $2k$ points with high probability. No row misses $C$ with high probability since $n2^{-|C|}=k2^{k-t+\ell}=o(1)$. The fresh exterior columns give all hits into the twelve classes, with probability of failure at most $12n2^{-2k}$. Section 6 therefore supplies a positive upper limit for the **specific** 17-point frame. This is the hand input called `kernelReadyLaw`.

### Lower bound

The following claim must hold uniformly over all successful assignments to the sample. We cannot restrict a proposed smaller positive image to the subsequence used for attainment. With high probability the bounds of Section 2 impose $0.9L\le |D|\le1.01L$, $L=\log_2 k$, on every realization. The [weighted kernel obstruction](RESERVE_INTERNAL.md#8-an-obstruction-from-an-independent-reserve-subset) gives $|U|>L/20$, since every other internal source outside $D$ hits $D$. We can also require $|A_1|\ge k/2$. For a fixed candidate $D$ the count missing it in $A$ is binomial with mean at most $k^{0.1}$. Failure costs $\exp(-\Omega(k))$ or less, beating the $\exp(O(L^2))$ choices of $D$ and the placement sum.

Given a specified placement, $E$, and candidate $D$, expose the internal edges determining $U$. The exterior words remain independent. For any nonempty pattern on $U,A_1$, its prescribed hits within $A$ have total available size at least $L/20$. An exterior trial with that pattern, a given mark bit and a given $D$ bit therefore has probability at least
$$
             c\,2^{-(k-1)+L/20-|D|}.
$$
This follows by requiring all misses, with each hit on a nonempty group costing at most a fixed factor. We can also require a $C$ hit. Since $|V|\sim n$ and $n2^{-k}\sim k$, the mean is at least $c' k^{0.04}$. The failure bound $\exp(-c' k^{0.04})$ survives the twelve patterns, all candidates $D$ and the expected placement count. In this union bound $U$ is determined by the candidate, without enumerating arbitrary subsets of $A$. All twelve refined exterior profiles and the five internal profiles thus occur uniformly. This is the hand input `kernelProfileLaw`.

A surjective bounded morphism preserves membership and hits under pullback. It therefore preserves $U=A\cap\neg\Diamond D$ and $A_1=A\cap\Diamond D$, and also the hits on these refined sets. Each distinct refined profile needs a distinct target vertex. Consequently a positive image carrying the nine rows has at least 17 vertices, even if its original four-test valuation was chosen independently of the sample. [KernelSeventeen.lean](../RandomKripke/KernelSeventeen.lean) proves this transfer, separation and the deterministic completion.

### Formula and the other unit targets

For a test letter $p$ write its bit as $p$ or $\neg p$, and its hit bit as $\Diamond p$ or $\neg\Diamond p$. Let $\rho_r$ conjoin the eight signed bits of a row. For the nine-row set $H$ take the formula
$$
 \neg\left(\mathsf U\bigvee_{r\in H}\rho_r\ \land\
               \bigwedge_{r\in H}\neg\mathsf U\neg\rho_r\right).
$$
Here $\mathsf U$ is the universal modality. This is `kernelExclusion` up to repetitions of rows. Failure realizes exactly $H$. The [positive image characterization](../RandomKripke/AlmostSureFMP.lean) and the two preceding arguments show that the formula is outside the almost sure logic and its smallest finite counterframe validating that logic has order 17. In Lean the countervaluation is unconditional. The theorem `kernel_formula_sharp` uses the two stated laws.

The table gives the unit orders from the three original windows of Section 4. [Minimum orders](RESERVE_MINIMA.md) gives a hand proof that five of these orders are sharp. In the remaining case it narrows the middle window to replace 139 by the sharp order 43.

| Location of $U$ | Upper | Middle | Lower |
|---|---:|---:|---:|
| $A$ | 17 | 43 | 25 |
| $C$ | 13 | 139 | 21 |

For $b=1$, the regular cells hit every $U\subset C$ with high probability since $k2^{-|U|}=o(1)$. In the upper and lower windows the sizes follow by listing the possible bits on the five internal pieces. Missing $A_1$ requires $U\subset A$ and a hit on $U$. Such rows see $C_1$, and their classes have size much larger than $k$ by (6). Missing $C_1$ is allowed only in the lower window and requires hitting $A_1$. All remaining choices on $U,x,D$ are free. Every resulting class exceeds $2k$ with high probability.

In the middle window all $R_A$ cells again exceed $2k$. For $U\subset A$, (8) gives two $R_C$ classes, one per mark bit, both hitting $U,D$. For $U\subset C$ it gives four classes hitting exactly one of $U,D$ and two hitting both. Those hitting both exceed $2k$. The other four, or the two classes when $U\subset A$, have size $k^{1-\alpha+o(1)}=o(k)$. Each source hitting both $A_1,C_1$ can have arbitrary bits into these smaller classes, with each resulting signature still of exponential mean. All remaining sources hit all of the smaller classes since there are only polynomially many such sources. Thus the two middle orders are $5+4+2+8\cdot4$ and $5+6+8\cdot16$ respectively.

## 8. Logic and reproduction

The guard requires four mutually exclusive nonempty tests, internal points missing $A,B$, and exterior points hitting $A$. There is no condition requiring a full-hit representative. Test formulas and the consequent must use only the listed operands for local diamonds, expanding local boxes by duality. Universal modalities and additional letters are allowed.

The [Lean transfer](../RandomKripke/DisjointReserves.lean) takes as hypotheses `fourDisjointNecessity` and `fourDisjointTargets`. These state the high probability support implication and the existence of positive images supplying all fixed non-mark copy requirements for passing tables with a unique mark. Sections 2–6 and the earlier full-row case supply them **on paper**. Under these hypotheses Lean proves both the guarded finite model property and equivalence of failure to a bounded finite presentation. The presentation need not itself validate the theory. Its relation connects a row to every point whose membership is contained in that row's hits. The bound is $2^s$ with $s$ the combined length of the subformula lists for the consequent and the four diamonds on tests. The proof uses the [exact-record filtration](../RandomKripke/ReserveDecision.lean).

The [solver](../experiments/disjoint_decision.py) uses the [table query syntax](RESERVE_MASKS.md#7-bounded-presentations-and-formula-search). It tries every passing table contained in the locally available rows, with one mark assignment and arbitrary non-mark copies. It reevaluates the returned presentation. For example the following query requires every point to hit $C$, every $C$ point to hit $D$, and every $D$ point to miss $D$ for a failure. The guard is implicit.

```sh
python experiments/disjoint_decision.py --query '{"tests":["A","B","C","D"],"formula":["not",["and",["U",["dia","C"]],["and",["U",["or",["not","C"],["dia","D"]]],["U",["or",["not","D"],["not",["dia","D"]]]]]]]}'
```

The query returns the nine-row presentation in Section 7. Its helper `expand_witness` transfers unit demands in the six growing cases to the targets of [minimum order](RESERVE_MINIMA.md), using 43 for either middle case. For repeated rows in the growing-set case the current implementation stops at the presentation. The proof of Section 5 gives a bounded menu, without identifying which member occurs for every such demand.

Run `python -X utf8 experiments/verify_disjoint_reserves.py` with Lean 4.36.0. The driver compiles and replays the dependency chain and checks the public types. [KernelOverlap.lean](../RandomKripke/KernelOverlap.lean) verifies both ratio inequalities for the integer expressions in (4). The [finite audit](../experiments/disjoint_reserves.py) checks (4) against 42 direct row counts and both moments against all 32,768 arrays on five sources and three reserve columns. It checks the catalogue by an independent bit-level scan, all twelve growing cases at unit demand including both orientations, and 128 bounded plans at demands one and two. It also checks the sequences of class counts in the [refinement criterion](ALMOST_SURE_FMP.md#a-criterion-using-only-valuations-on-the-sample). The [small-model audit](../experiments/refinement.py) compares those counts to exhaustive quotient searches on all 33,033 models with two letters and at most three points, including the empty model. The finite checks do not establish the limiting estimates.
