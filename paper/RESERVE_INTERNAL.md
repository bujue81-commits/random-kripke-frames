# Partial internal hits in the presence of a mark

**Hand proof for review.** This extends the [reserve membership criterion](RESERVE_MASKS.md). In particular, a core point can now miss a reserve test, and two points of the same membership can have different hits. The [Lean theorem](../RandomKripke/ReserveInternal.lean) takes the two probability assertions as premises. The unrestricted finite model property of $\mathrm{ML}_{as}$ remains open.

## 1. Exact supports

Use the fair labelled directed model, loops included. A row specifies the set of tests true at the point and the union of memberships over its successors. Every listed row must occur with a specified positive lower demand, and unlisted rows are forbidden. Use distinct tests $A,B$ and a nonempty finite set $J$ of further tests. Let $\mathcal M$ be a family of nonempty subsets of $J$ covering $J$, and $\mathcal H$ the unions of its subfamilies, including $\varnothing$.

| Membership | Allowed form of the hit set |
|---|---|
| $A$ alone (core) | $H\in\mathcal H$ |
| $B$ alone (mark) | $H\in\mathcal H$ |
| $M\in\mathcal M$ (reserve) | $H\in\mathcal H$ |
| Empty (exterior) | $A$, optional $B$ with bit $u$, and $I\in\mathcal H$ |

The first three kinds are **internal**. All tests occur. We assume **each present reserve membership $M$ has a row $(M,J)$**. Other internal rows may be chosen freely within the displayed forms. Write $F_I$ for the set of bits listed at $I$ in the exterior rows.

* A membership $M$ is **safe** when every attainable $I\supseteq M$ has $F_I=\{0,1\}$. Let $\mathcal G$ be their family and $T=\bigcup\mathcal G$.
* Let $K$ be the intersection of the hits of all internal rows. Call the case $F_\varnothing\ne\varnothing$ **critical**. Define
$$
\mathcal R =
\begin{cases}
 \{I\in\mathcal H:T\subseteq I\} & \text{in the critical case},\\
 \{J\} & \text{otherwise}.
\end{cases}
$$

**Criterion.** There is a fixed finite positive image realizing the table and demands exactly in the following cases.

1. There is just one mark row and its demand is one.
2. For every $I\in\mathcal R$ the core row $(A,I)$ occurs, and there is a safe membership $G_I\subseteq K$ with a row $(G_I,I)$.

Here a positive image is a fixed frame onto which a surjective bounded morphism exists with positive upper limiting probability. Failure of either condition makes realization probability tend to zero. Different $I$ can use different $G_I$. When all internal hits are $J$, the critical test reduces to $T=J$ together with existence of a safe membership. Indeed $T$ itself is attainable.

**Example.** Take two disjoint memberships $1,2$ and write $12$ for their union. Give both exterior bits to $1,12$, just bit one to the empty union, and neither bit to $2$. Then $T=1$ and $\mathcal R=\{1,12\}$. Take core hits $1,12$, mark hit $1$, and reserve rows $(1,1),(1,12),(2,12)$. This passes even though the safe memberships miss index 2. Removing either $(A,1)$ or $(1,1)$ excludes it. With the empty-union row deleted, both removals are allowed. The [finite check](../experiments/reserve_internal.py) expands a 1027-point target for the original example and a 301-point target after just the empty-union deletion.

## 2. Uniform exclusion

Write $S=A\cup B$. No internal point sees $S$, and every exterior point hits $A$. Thus $S$ is independent and every source hitting $B$ hits $A$. The [mark cap](../RandomKripke/ReserveSupport.lean) gives $B=\{x\}$ with high probability uniformly over assignments. As in [the placement estimates](RESERVE_MASKS.md#2-uniform-necessity), $(S,x)$ is successful, $E$ is exactly the set outside $S$ missing $S$, and $V$ consists of the remaining points. Write $k=|S|$, $t=|E|$. Given the placement and identity of $E$, all edges into $E$ are fresh. The rows in $V$ have independent fair mark bits and independent uniform nonzero words on $A$.

We recall the bounds used from that section. One can restrict to constantly many sizes with $n2^{-k}/k$ arbitrarily close to one and $t/k$ arbitrarily close to one. The placement mean is $O(\sqrt k)$ in total there and $O(1)$ per $(k,t)$. In the critical case one may also impose $t\le\log_2 n+C$ at cost $O(2^{-C})$ in the upper limit, by summing the probability of an exterior miss. This cutoff imposes no conditioning on any individual edge into $E$.

The exterior argument there works without any internal full-hit assumption. For an attainable $I$, specify just the $s$ points of $E$ with labels contained in $I$ and those labels. A row of $V$ with a prescribed mark bit misses the complement and hits every specified label class with probability at least $2^{-1-p+s-t}$, where $p=|\mathcal M|$. This is a sufficient event for the exact exterior row. At most $(2kp)^s$ choices are needed for each $s$.

* Every membership with at least $\delta k$ points is safe with high probability for any fixed $\delta>0$. Narrow the window for $t/k$ to width less than $\delta/2$. The mean for each required bit then grows exponentially in $k$, so the missing-event bound survives the union.
* At the critical cutoff, all unsafe memberships together have at most $(\log_2 k)/3$ points with high probability. Indeed for $s\ge(\log_2 k)/(3p)$ the mean is at least $c_{C,p}2^s$. Summing $(2kp)^s\exp(-c_{C,p}2^s)$ over these $s$ costs less than any inverse polynomial in $k$.

Now fix a tuple of at most $d=|J|+2$ internal sources. We show that for each required $I$ there is a core source seeing $I$, and a **safe** reserve source seeing $I$ and receiving from every member of the tuple. For $I=J$ prescribe outgoing edges to one representative of every membership. For other required $I$, prescribe outgoing edges to one representative per membership contained in $I$ and nonedges to every reserve point whose membership is outside that list. Every excluded point has unsafe membership because $T\subseteq I$.

For core candidates the outgoing prescriptions alone suffice. For reserve candidates add the incoming prescriptions from the tuple. Omit all named vertices from both candidate sets. For fixed names, each set has $\Theta(k)$ candidates and the trials within it are independent, since the candidates lie outside the named endpoints. Individual success probabilities are at least $2^{-p-d}$ for $J$ and $2^{-p-d}k^{-1/3}$ otherwise. With probability of failure $\exp(-\Omega(k^{2/3}))$ or smaller there are at least a constant times the corresponding mean many successes, by binomial tails. For $J$ the linear number of successes includes a safe class by the first bound above. For the other hits the number exceeds the total unsafe population. Take the union over $\exp(O((\log k)^2))$ choices of names, tuple and prescriptions **before** using an assignment. This also absorbs the placement mean. Finally let $C$ grow. This proves the extension assertion called `internalNecessity` in Lean.

For each index missed by some internal source choose one such source. A safe successor common to this tuple has membership contained in $K$, since otherwise an index missed by its selected source would be hit. This gives condition 2. Exact rows and lower demands pull back along surjective bounded morphisms, so exclusion also holds on all positive images.

## 3. Target common to both constructions

Fix a passing support, choose $G_I$ as above, and take $b\ge1$ at least the largest non-mark demand. We specify the target by pieces of a partition that will be realized in the sample. Each piece gives one target vertex. Individual points of the sets below are singleton pieces. All parameters of the target are fixed independently of $n$.

* In the upper case (no empty exterior hit) the large membership family is $\mathcal L=\{G_J\}$. The other memberships are small and will each have $L$ pieces. In the critical case $\mathcal L=\mathcal G$. There are no separate small pieces in this case.
* Let $U$ contain $b$ individual core points per core hit outside $\mathcal R$. Let $D$ contain $b$ individual points per reserve row except the following regular rows. In the upper case omit every $(M,J)$. In the critical case omit every $(M,J)$ with $M\in\mathcal G$ and every $(G_I,I)$ with $I\in\mathcal R$. Thus $D$ includes all unsafe memberships in the critical case. Write $a=|U|$, $m=|D|$. The **special sources** are $x,U,D$, each with its own required hit $H$.
* Call an exterior pair exceptional when its union contains no member of $\mathcal L$. Take an ordered list $W$ of $b$ individuals per exceptional pair. In the critical case pad by repeating an entry until $2^r\ge b|\mathcal L|$, where $r=|W|$. The empty union supplies an entry then. Put $w=2^{r+m}$.
* The regular core $A_0=A\setminus U$ and the large reserve $C$ have $L$ pieces each. Every regular piece (including the small pieces) has an outgoing word on $W,D$, hits every large and small piece and misses $S$. In the upper case take $L=gw$ for the least positive $g$ with $gw\ge b$, using $g$ copies of each word for each kind. Every regular internal source therefore sees $J$.
* Special sources miss $S$, see all of $W$ and hit exactly the points of $D$ whose memberships are contained in their prescribed $H$. In the upper case they hit all large pieces and exactly the small pieces with memberships contained in $H$. Each $W$ source sees all of $A,W$, the specified mark bit, and no large piece. In the upper case it misses $D$ and sees every small piece whose membership is contained in its union and no others. In the critical case it sees exactly the points of $D$ with memberships contained in its union. These rules supply the prescribed unions by attainability.

**Critical pieces.** Let $P$ be the list of special sources with $T\not\subseteq H$, and $s=|P|$. Take $L=w2^s$. Use $2^s$ copies of each word for $A_0$. Index the large pieces by their word and a vector $v$ of $s$ incoming bits from $P$. The other special sources see all large pieces. For a word let
$$
 I = T\cup\bigcup\{M(y): y\in D\text{ is hit by the word}\}.
$$
All such $I$ belong to $\mathcal R$, and every required $I$ is generated this way since $D$ includes the unsafe memberships. The regular core and large sources see exactly this $I$. Use membership $G_I$ for the large piece, with the following changes on words hitting all of $D$, where $I=J$.

1. For $v=0$ cycle through $\mathcal L$ using the $2^r$ words on $W$.
2. For $v$ with just coordinate $z$ set, use the same cyclic choice if that membership is contained in $H_z$. Otherwise keep $G_J$.

Every changed label has a full row by hypothesis. Every regular core hit, every regular reserve row and every safe membership with hit $J$ now has at least $b$ copies. Indeed the proper required hits use words missing some of $D$, with all $2^r$ choices on $W$. A restricted source sees only labels contained in its hit, and the single-coordinate words supply all such safe labels. The unrestricted sources see all safe labels. Together with $D$ this realizes each special hit.

## 4. Exterior vertices of the target

Removing $U$ from the regular core can produce exterior points that hit only $U$ within the core. Their classes have order $k$, which requires recording access to them separately.

**Light classes.** Make one vertex for each nonempty subset of $U$, mark bit and word on $W,D$. It sees exactly those destinations among $S,W,D$, including no regular core piece, and sees every large and small piece. Its reserve hit contains a large membership, so both exterior bits are available. There are $2w(2^a-1)$ such vertices, possibly zero. All sources described so far, including every light vertex, see every light vertex.

**Bulk classes.** For remaining exterior sources record arbitrary bits on $x,U,W,D$ and on all small pieces. Record missed regular core, large and light pieces, with weights $1,1,L/w$ respectively. Keep all lists of weight below $L$. In the critical case distinguish the large piece with all bits zero. Also keep mixed lists of exactly $L$ regular core and large misses that miss no light piece and leave the distinguished piece visible. Here mixed requires a miss of each of the two kinds.

Each list leaves both a regular core and a large piece visible. Create $b$ vertices per retained signature seeing exactly the indicated destinations so far. Every vertex of the target sees every bulk vertex. All other edges are absent. These rules include loops. They give only listed rows. For any nonexceptional exterior union, hit all core and light pieces, and exactly the reserve destinations whose labels are contained in that union. Fewer than $L$ large pieces are missed. This realizes both bits with at least $b$ copies each. Thus no multiplicity assumption on light vertices is needed.

## 5. Preparing the sample

Take $n=k2^k$ on the two subsequences below. Work with a specified successful placement, conditioning also on $E$ of the indicated size. Take the first $a$ points of $A$ for $U$ and the first $m$ points of $E$ for $D$ by label. Require the edges from $x,U,D$ into $D$ as in Section 3 at fixed positive cost. The edges into $S$ already have the required form at internal sources. Write $q=\sqrt k$.

### Upper case

Take $q=2^h$ and $k+q\le t\le k+2q$. The interval has conditional probability tending to $\Phi(2)-\Phi(1)>0$ given the success. Expose the edges from all special sources to $E\setminus D$. Each incoming bit vector has a linear number of destinations with high probability. Let $N$ be the pool with all these bits zero and $u=|N|$. Fix a lower bound $u\ge c k$ with $c>0$ below the limiting proportion.

If $r>0$, divide $V$ into $r$ nearly equal blocks. Select the first row in each block with its prescribed mark bit and exactly $j=\lceil4q/h\rceil$ hits on $E$, all in $N$. Its qualification probability $p_j$ satisfies
$$
 p_j=2^{-t-1}\binom uj,\qquad
 np_j\ge k2^{2q-1},\qquad p_j\le 2^{-k+o(k)}.
$$
Indeed $jq=o(k)$ so $jq\le u$ eventually, and $\binom uj\ge q^j\ge 2^{4q}$. The upper bound follows from $u^j$. The [integer block estimate](../RandomKripke/ReserveSparse.lean) allows the ambient word length $t$ and the pool size $u$ to differ. All blocks succeed with high probability. Given the first successful indices the supports are independent uniform $j$-subsets of $N$, disjoint with probability at least $1-\binom r2 j^2/u=1-o(1)$. These choices fix $W$.

Split each selected support nearly evenly among all small memberships contained in its union. This is a nonempty list since the union is nonempty and contains no large membership. For **each** small membership $M$ also take $j$ unused positions whose incoming bit at each special source $z$ is precisely $[M\subseteq H_z]$. All required vectors have linear supplies. Only $O(j)=o(q)$ positions are used. The remaining points of $E\setminus D$ form $C$, with membership $G_J$. When $r=0$ just use the additional allocations.

The words to $W,D$ from $A_0,E\setminus D$ are fresh and independent. At each small portion split separately by word, divide each word group evenly up to rounding into $g$ parts, and merge corresponding parts across portions of the same membership. Every portion supplies $\Omega(j)$ points to each of its pieces with high probability. This yields exactly the small-piece hits by $W$ and the special sources. The latter see every large piece with high probability because each has linearly many destinations in $C$ before the independent word split. Use an independent random permutation within each word group before rounding. For each special source and word, linearly many of its destinations have that word with high probability. The permutation makes a fixed copy miss them with exponentially small probability. A successful auxiliary choice suffices for existence of the partition.

Split $A_0,C$ by the same words into $g$ copies per word. Impose piece sizes within $q/(10L^2)$ of the respective averages $(k-1-a)/L$ and $|C|/L$. This has conditional probability bounded below by a constant, by the multinomial central limit theorem on each zero-sum hyperplane, or by rounding when $w=1$. The estimates are uniform in the preceding choices. Each $W$ source has an independent uniform nonzero word on $A$. Require it to hit all of $U$, at fixed positive cost, and every regular core piece, with conditional probability tending to one. Require all edges from $x,U,D,W$ into $W$ at further constant cost.

### Critical case

Take $k=2^h$, $t=k+h+m$ and $C=E\setminus D$. Select for $W$ exactly the rows of $V$ missing $C$, ordered by label. The count has law $\operatorname{Bin}(|V|,1/n)$, so the probability of $r$ tends to $e^{-1}/r!$. Given these identities require the bits from $W$ to $x,U,D,W$ and from $x,U,D$ to $W$ as specified. This costs a fixed positive factor in the limit. As above $W$ hits all regular core pieces with high probability. The remaining exterior rows are conditioned to hit $C$.

Partition $C$ by the word to $W,D$ and the vector from $P$. These are disjoint directed edges, even when a source in $P$ belongs to $D$. Partition $A_0$ by words and round evenly into $2^s$ copies per word. The two multinomial vectors are independent. Put every regular core piece within $q$ of $(k-1-a)/L$. Require every nondistinguished large piece to have size between $|C|/L-4Lq$ and $|C|/L-3Lq$, with the distinguished piece absorbing the remainder. These regions have nonempty relative interiors on the respective centered hyperplanes after normalization by $q$, with rounding error $O(1)$. The central limit theorem gives a fixed positive lower bound. Special sources outside $P$ have fresh edges into $C$ and see every large piece with high probability.

In both regimes the remaining required hits from regular internal sources into the large and small pieces use fresh edges from $A_0,E\setminus D$ into $E\setminus D$. The number of sources is $O(k)$, and the smallest such piece grows faster than $\log k$, so these hits hold with high probability.

## 6. Light and bulk counts

The next steps control the distribution after selecting $W$. All conditional assertions are for the specified placement. In the upper construction, given the selected indices and supports, each preceding candidate in its block is individually conditioned to fail the row test, and every later candidate has its original law. This factorization follows by specifying the first success in each block. The tests involve the mark and $E$ only. In the critical case the only restriction on $V\setminus W$ so far is to hit $C$. Neither selection used any column of $V\setminus W$. To justify such freshness for random sets, first fix their identities and inspect the events specifying those identities.

**Light counts.** Classify the rows in $V\setminus W$ by whether they miss $A_0$. This depends only on their uniform nonzero $A$ words. Those missing $A_0$ must hit a nonempty subset of $U$. A specific such subset and no other hits in $A$ has probability $1/(2^{k-1}-1)$. Hence the total number of light points is $O(k)$ with high probability. Give them their mark bits and words to $W,D$. In the critical case these are independent fair bits. In the upper case the joint law on these $O(k)$ rows, including their reserve edges, differs from the original law by at most $O(k p_j)=o(1)$ in total variation, conditional on the identities missing $A_0$. This follows by coupling each previously unsuccessful candidate with its unconditioned law at cost at most $p_j$.

Under the uncorrected law each specified light class has probability
$$
 \frac{1}{(2^{k-1}-1)2w}
$$
per trial and mean $k/w+o(1)$. Require each class to have size in
$$
                  [k/w+10L^2q,\ k/w+11L^2q].
$$
For the fixed number of classes this event has limiting probability strictly positive. The centered multinomial counts divided by $q$ converge to independent normals of variance $1/w$. Indeed the covariance between distinct normalized counts tends to zero, and each summand in a fixed linear combination is $O(1/q)$, so the triangular array central limit theorem applies. The rare classes do not exhaust the trials. When $a=0$ there are no restrictions here. All light sources see every large and small piece with high probability, by a union bound under the uncorrected law, using the nonzero conditioning on $C$ in the critical case. The coupling preserves the joint lower bound. Given these identities, edges into light columns are still fresh. All $O(k)$ nonbulk sources hit every light class with high probability.

**Bulk counts.** Fix the light identities and assignments. The other rows have independent uniform nonzero words on $A_0$ with fair bits on $U$. Before the upper first-success correction, the probability of a specified possible signature has the form
$$
 z=\frac{2^{-1-a-r-m-M}}{(1-2^{-|A_0|})\,\eta}
       \prod_{Q\ \mathrm{hit}}(1-2^{-|Q|}),
$$
where $\eta=1$ in the upper case and $\eta=1-2^{-|C|}$ in the critical case. The product runs over hit regular core, large, small and light pieces. The exponent $M$ sums actual sizes of all missed pieces of these kinds. The bits to $x,U,W,D$ have already been counted separately. A possible list leaves some regular core piece and, in the critical case, some large piece. In the upper case a preceding candidate has corrected probability between $\max(0,z-p_j)/(1-p_j)$ and $z/(1-p_j)$, since the additional nonzero condition on $A_0$ is independent of qualification. After all the conditioning, distinct bulk rows remain independent on these columns.

We verify the separation by weight. Each unit contributes $k/L+O(q)$, and all small misses together cost $o(q)$. Thus below weight $L$ one has $M\le k-k/(2L)$ eventually, and above it $M\ge k+k/(2L)$. At equality there are three cases.

* With a light miss, its positive deviation is at least $10L^2q$. Negative deviations from the other pieces total at most $4L^2q+Lq+O(1)$, so $M\ge k+q$.
* With no light miss in the upper case at least one large piece must be missed, since all of $A_0$ cannot be missed. The excess $|C|-k\ge q-o(q)$ and the rounding windows give $M\ge k+q/(2L)$.
* With no light miss in the critical case the list is mixed. If the distinguished piece stays visible then the large-piece deviation is at most $-3Lq$. If it is missed the deviation is at least $3Lq$ by taking the complement among the large pieces. Core deviations total at most $Lq$, and the shifts in the means are $O(\log k)$. Hence $M\le k-q$ on retained lists and $M\ge k+q$ on rejected ones.

In the upper case all retained probabilities dominate $p_j$ by an exponentially growing factor. Since $n=k2^k$, in both cases every retained class has expected size growing faster than any polynomial in $k$, while the total expected number of forbidden rows tends to zero. The number of classes is fixed. Variance bounded by the mean for each sum of independent indicators gives at least $bk^3$ points per retained class and no forbidden rows with high probability. Split each retained class by labels into $b$ nearly equal parts. The columns of these bulk vertices have never been inspected. A union bound over all sources and the fixed number of new parts costs $O(n2^{-k^3})$. This completes the surjective bounded morphism to the specified fixed target.

## 7. Probability transfer, logic and reproduction

In the upper case let $Y$ count successful placements at $k$, before restricting $t$. In the critical case let $Y$ count successes with the prescribed $t$. In the first case use the [second moment for a missing singleton](CRAIG_DEPTH.md#a-missing-member-recurs), $\mathbb E Y^2\le16(\mathbb E Y)^2$ along the chosen subsequence for large $k$. In the second case use the [specified-count calculation](RESERVE_SUPPORT.md#a-specified-blank-count) with the [fixed shift](RESERVE_MASKS.md#5-the-empty-union-occurs-keep-bounded-suppliers), giving $\mathbb E Y\to1/(2\pi)$ and $\mathbb E Y^2\le \mathbb E Y+(\mathbb E Y)^2+o(1)$. The second calculation is a hand argument. If $Z$ counts completions, counting a placement at most once, the uniform conditional bounds above give $\mathbb E Z\ge c\mathbb E Y$ for some constant $c>0$. Since $Z\le Y$, Cauchy–Schwarz gives a positive lower bound on $\Pr(Z>0)$ along the sequence. This proves the target assertion on paper.

The logical guard requires every test to occur, exclusive core and mark memberships, no internal hits of the core or mark, a core hit at each exterior point, and a full-hit representative for each present reserve membership. For tests closed under local diamond operands and a consequent using only those operands, this gives a guarded finite model property. Universal boxes are allowed. Enumerating the finite supports and their targets with $b$ equal to two raised to the number of subformula occurrences of the guarded formula gives a decision procedure in principle. The copies transfer the distinct truth vectors of each row, and the single mark suffices by the mark cap. The [presentation theorem](../RandomKripke/InternalDecision.lean) gives a smaller search bound of $2^l$ where $l$ counts the parts of the consequent and of each diamond on a test, with repetition. It assumes the same two probability inputs. The reduction uses exact membership and hit records in both directions. On the finite presentation a source sees a point precisely when that point's membership is contained in the source's recorded hits.

### Searching for a failure

The [partial-hit solver](../experiments/internal_decision.py) uses the same query format as the [all-full solver](RESERVE_MASKS.md#7-bounded-presentations-and-formula-search). The first two tests are the core and the mark. An example asks whether every core point sees the first reserve.

```sh
python experiments/internal_decision.py --query '{"tests":["A","B","C","D"],"formula":["U",["or",["not","A"],["dia","C"]]]}'
```

For each guess of the universal truth values and present membership family, take all locally possible exterior rows with attainable hits. Enumerate a nonempty union $Q$ of safe memberships and a single possible mark hit containing $Q$. Keep all possible core and reserve rows with attainable hits containing $Q$. Check the criterion and, if it fails, try dropping both empty-union exterior bits. Require all the full representatives throughout. Use the shared search for private assignments and global witnesses, with capacity one on the mark.

For completeness, start with any witnessing support. Enlarging the exterior support at fixed memberships only increases the safe family. In the critical case this can only shrink the collection of required hits. In the upper case we can still drop the empty-union bits. Choose $Q$ to be the union of the old $G_I$ over the old required hits. Every old internal hit contains $Q$, and the new internal hits also contain every one of these chosen memberships. Therefore a passing superset with the same mark is generated. Its extra rows respect all true universal boxes by local consistency, and its old rows can retain every witness of failure. Conversely, the solver reconstructs and reevaluates each returned presentation. The check of the example in Section 1 also transfers its eleven rows to a full target and reevaluates the countervaluation. This uses the hand criterion for positivity.

### Verification

* [ReserveInternal.lean](../RandomKripke/ReserveInternal.lean) proves the syntax and semantics, the finite tuple reduction and mark uniqueness under the established cap. Its theorem `internal_guard_fmp` assumes `internalNecessity` and `internalTargets`. Section 2 and Sections 3–7 respectively are hand proofs of these inputs for distinct core and mark indices with at least one reserve test. [ReserveSparse.lean](../RandomKripke/ReserveSparse.lean) proves the pool supply and block bounds unconditionally.
* Run `python -X utf8 experiments/verify_reserve_internal.py` with Lean 4.36.0. The finite audit counts supports with one mark row at unit demand, including zero internal hits among the candidates. For $h=|\mathcal H|$ and $p=|\mathcal M|$ the denominator is $(2^h-1)h\,2^{p(h-1)+2h}$. Core supports lacking $J$ and internal hits with no common membership can be discarded before exterior enumeration. The script checks the projection of every accepted plan in the two-index census and expands small ones. The finite audit cannot establish the asymptotic estimates.

| Present memberships | Accepted | Candidates | Accepted with all internal hits full |
|---|---:|---:|---:|
| $12$ | 4 | 192 | 4 |
| $1,2$ | 292 | 983,040 | 10 |
| $1,12$ or $2,12$, each | 76 | 21,504 | 16 |
| $1,2,12$ | 1,056 | 7,864,320 | 64 |

An independent bit-level scan visits all 983,040 disjoint two-index candidates. Of the 292 passes, 72 are critical and lack a safe cover. The example in Section 1 belongs to these 72.

## 8. An obstruction from an independent reserve subset

**Additional hand result.** Drop the requirement of full-hit representatives. Keep the placement assumptions of Section 2. Uniformly with high probability, every nonempty independent $D'\subseteq E$ is missed by **more than $(\log_2 k)/20$** sources in $(S\cup E)\setminus D'$. Independence includes absence of loops. This applies to adaptively chosen subsets, including a test extension specified by a valuation.

For the zero-miss case, such a set with no outside misses would be a kernel of the internal digraph contained in $E$. Fix a placement and the identity of $E$, and write $N=k+t$, $\ell=|D'|$, $p=2^{-\ell}$. The expected number of such kernels of size $\ell$ is
$$
 \binom t\ell p^\ell(1-p)^{N-\ell}
 =\frac{\binom t\ell}{\binom N\ell}\Pr(\operatorname{Bin}(N,p)=\ell)
 \le (t/N)^\ell .
$$
There are $2^\ell$ possible words on the chosen columns in each internal row. The $\ell$ rows inside must use the zero word and each other row must avoid it. [ReserveKernel.lean](../RandomKripke/ReserveKernel.lean) proves the binomial coefficient comparison and the last inequality after clearing denominators, with any rational upper bound on $t/N$ at most one.

To allow misses, set $r=(\log_2 k)/20$ and let $X$ count outside misses of a specified $D'$. The inequality $[X\le r]\le8^{r-X}$ and independence give the following bound on the expected number of bad sets of size $\ell$.
$$
  8^r\binom t\ell p^\ell (1-7p/8)^{N-\ell}
  \le k^{3/20}\left(\frac{8t}{7N}\right)^\ell .
$$
Indeed one outside row contributes $1-p+p/8$. To obtain the inequality use the binomial mass at $\ell$ with parameter $7p/8$ and the same coefficient comparison. The weighted inequality and the asymptotic sum here are hand arguments.

Restrict to $t\le1.1 k$ using Section 2. Then $8t/(7N)\le88/147<3/5$. Summing the geometric bound for $\ell\ge0.9\log_2 k$ gives $o(k^{-1/2})$, because $0.9\log_2(5/3)>0.65$. For smaller $\ell$, $N-\ell\ge k$ and $kp\ge k^{1/10}$. The sum of the left sides is at most $\exp(O((\log k)^2)-7k^{1/10}/8)$, also $o(k^{-1/2})$. The placement mean is $O(\sqrt k)$, proving the uniform claim. This proof does not require the critical cutoff.

**Application.** Use disjoint reserve tests 1 and 2. Give $A,B,1$ only hit $12$ and give 2 only hit $1$. Retain both exterior bits at $1,12$ and no other exterior rows. The second reserve has no full-hit representative, so Section 1 does not classify this input. The common safe membership 1 alone does not detect the obstruction. The set of points of membership 2 would be independent and every other internal source would hit it. The estimate excludes this table on positive images. The conclusion still holds if a bounded number of internal sources outside this set are allowed to miss it. If an extra row missing 2 has only a **lower** demand, its population could diverge. The present estimate alone does not settle that variant.
