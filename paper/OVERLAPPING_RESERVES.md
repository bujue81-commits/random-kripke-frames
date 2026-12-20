# A partial row on the intersection of two reserves

**Hand proof for independent review.** This covers a family outside both [the full representative criterion](RESERVE_INTERNAL.md) and [the disjoint case](DISJOINT_RESERVES.md). Here the intersection has only a partial hit and the second exclusive membership has a full hit. The second moment and completion in this note have not been formalized.

## 1. Family and claim

Use the fair directed model including loops. The nonempty memberships are $A$ (core), $B$ (mark), $P$ (only reserve $C$), $Y$ (only reserve $D$), $Z$ (both reserves). No point has any other nonempty membership. Thus the two tests are $C=P\cup Z$ and $D=Y\cup Z$. Internal points, those with nonempty membership, miss $A,B$. All other points are exterior and see $A$. Record the membership and the exact hit set at every point. Every listed row has an arbitrary fixed positive lower demand. No other row is allowed.

Assume that **every** point of $Z$ hits $C$ alone and **some** point of $Y$ hits both reserves. The table below gives the proposed necessary and sufficient conditions for realization on a fixed finite positive image. Here $CD$ means seeing both reserves. The mark bit of an exterior point states whether it sees $B$.

| Membership | Requirements |
|---|---|
| $A,P,Y$ | For each, the row with hit $CD$ is required. The row with hit $C$ alone is optional. No others are allowed. |
| $Z$ | Only $C$, by hypothesis |
| $B$ | One point, hitting either $C$ or $CD$ |
| Exterior | Both mark bits for $C$ and $CD$. Arbitrary subsets of the bits for $D$ alone and for neither reserve. |

In this family with one mark row of demand one the count is $2^3\cdot2\cdot4^2=256$ passing supports out of $15^2\cdot8\cdot4\cdot256=1{,}843{,}200$. Exchanging the reserve names gives another disjoint family. For example we can require full hits at $A,B,P,Y$, both exterior bits at the empty hit, and just one at $D$ alone. In the disjoint case with all $D$ points missing $D$ the same compulsory hits at $A,B,P$ would have ruled out realization.

**Necessity.** Apply the [common successor argument at the full hit](RESERVE_INTERNAL.md#2-uniform-exclusion), which requires no full representatives. The mark is unique with high probability and there is a full core row. A safe reserve membership with a full row is contained in the common internal hit. Since $Z$ sees only $C$, this must be $P$ and all internal points see $C$. Safety of $P$ forces both exterior bits at $C,CD$. This proves that every violation has realization probability tending to zero. Realizations pull back along surjective bounded morphisms.

## 2. The scale and a candidate

Fix $b\ge1$ at least the maximum non-mark demand. List exactly $b$ copies of each required exterior row missing $C$, in a fixed order, with total length $w$. Choose a power of two $c\ge 64 b 2^w$ and then an integer $h>100c+2b+2w+10$. Let $r$ tend to infinity through powers of two. Put
$$
  k=cr2^r,\qquad n=k2^k,\qquad t=\log_2 n=k+\log_2 k,\qquad p=2^{-r}.
$$
The integer $k$ is also a power of two. Use [a successful placement with exactly $t$ blanks](RESERVE_SUPPORT.md#a-specified-blank-count). In detail $S=A\cup\{x\}$ is independent, $|S|=k$, $B=\{x\}$ and nobody hits just $x$ in $S$. The set $E$ of points outside $S$ missing $S$ has size $t$. Write $V$ for the remaining points. Given this placement and $E$, words from $V$ into $A$ are independent uniform nonzero words, mark bits are fair and independent, and the columns of $E,V$ are fresh. It suffices to complete with probability bounded below for each specified placement and $E$.

For each $r$-set $T\subset E$ use its first $h$ elements in label order for $Y$, the rest for $Z$, and set $P=E\setminus T$. Thus $D=T$. If a $Y$ row missing $D$ is requested, set aside the first $b$ points of $Y$ as $Y_-$, otherwise put $Y_-=\varnothing$. Put $Y_+=Y\setminus Y_-$. Let $H$ consist of $Z,Y_-$ and also $x$ if its row misses $D$. The following tests define a candidate.

1. All rows of $H$ miss $T$. In each of $A,P$ where a partial row is forbidden, require every point to hit $T$. Let $m$ be the number of such required sources. Leave $Y_+$ and a full mark for completion.
2. The exterior points missing $P\cup Z$ are exactly a list $W$ of length $w$. In label order require the listed mark bits, and the all-zero or all-one word on $Y$ according to whether the row misses or hits $D$.
3. Every source in $T\cup\{x\}$ sees every member of $W$.

The second test has probability $a_k$ tending to a positive constant. The count is binomial with $|V|$ trials of probability $2^h/n$, and each prescribed additional word costs $2^{-h-1}$. The third test uses fresh columns for each specified $W$. The single candidate probability is therefore
$$
        a_k 2^{-w(r+1)} p^{|H|}(1-p)^m.                              \tag{1}
$$
This choice leaves $h-|Y_-|$ points of $T$ free from the internal blank requirement. That constant will offset even the cost of requiring edges to all of $W$.

## 3. Overlap estimate

Let $N$ count candidates. Consider two choices $T,T'$ with $j$ common points. Expose first the edges from $V$ to $E$ and the mark bits. This fixes both lists if they exist. Bound the joint probability of the two list requirements by one. In the joint third tests at most $w(j+1)$ ordered pairs are shared, regardless of which lists occurred. The remaining tests use internal sources and destinations in $E$.

Compare the joint probability of the internal tests with the product of their probabilities. Blank requirements share at most
$$
                 j\big(\min(j,r-h+b)+1\big)
$$
ordered pairs. If a row has a compulsory hit in one test and a blank in the other, drop its hit. Dropping all hits on $T\cup T'$ from both tests costs at most $(1-p)^{-4r}=1+o(1)$ in the ratio. For a remaining row with two hit requirements the ratio is
$$
   \frac{1-2p+2^jp^2}{(1-p)^2}
      \le \exp(4\,2^jp^2).
$$
There are at most $3k$ such rows. All factors use distinct ordered pairs across sources. With a constant independent of $r,j$, the ratio to the square of (1) is bounded by
$$
    O(1)\,2^{j(\min(j,r-h+b)+1+w)}
                  \exp(12cr\,2^{j-r}).                             \tag{2}
$$
In particular it is bounded at $j=0$, even though the lists can be correlated.

For fixed $T$ the fraction of choices at overlap $j$ is at most $\binom rj(r/t)^j$ by a union bound over $j$-subsets. For $1\le j\le r/2$, use $\binom rj\le r^j$. The weighted sum of (2) is $o(1)$ by the geometric bound with base $(r/c)2^{-r/2+1+w}$. For $j>r/2$, use $\binom rj\le2^r$. Each summand is bounded by
$$
          O(1)\,2^{r-(h-b-1-w)j}\exp(12cr),
$$
exponentially small in $r$ by the choice of $h$. This includes identical sets. Thus $\mathbb E N^2=O((\mathbb E N)^2)$. It remains to complete a specified candidate at a uniformly positive conditional cost. Counting only completed candidates preserves a constant fraction of the first moment, and their second moment is bounded by the one just proved.

## 4. Completing a candidate

All assertions below condition on one specified candidate and its list. No selection of a first successful candidate is used. The constants $b,w,c,h$ are fixed throughout. Keep $x$, the points of $Y$, and the points of $W$ as singletons. Partition $Z$ into $b$ nearly equal pieces by label order. Require $Y_+$ and a full mark, if present, to see all of $Y$ and hit each piece of $Z$. Also require all edges inside $W$. These requirements have uniformly positive conditional probability by freshness. Members of $H$ already miss all of $T$.

### Internal cells

Partition each of $A,P$ by the exact word on $Y,W$, the set of pieces of $Z$ hit and an independent uniform label among $b$ choices. For a class in which a partial row is forbidden, exclude exactly the patterns missing all of $T$. All other patterns are possible. The two count vectors are independent multinomials given the list. In particular the restriction to a nonzero word on $T$, when imposed, multiplies the allowed probabilities by $1/(1-p)$.

* A cell missing all of $Z$ has mean $(1+o(1))cr2^{-w}/b$, by prescribing all $r$ bits on $T$. With high probability each such cell has between $8r$ and $2cr$ points. Call their unions $U_A,U_P$ within the respective memberships. In particular both unions have size $O(r)$.
* A cell hitting $i\ge1$ pieces of $Z$ has mean within fixed factors of $k2^{-r+i(r-h)/b}$, at least $k^\delta$ for a fixed $\delta>0$ and all large $k$. Call these the regular cells of $A,P$. Write $A_1=A\setminus U_A$, $P_1=P\setminus U_P$. Each has size $k+O(r)$.

These estimates follow from binomial tails and the fixed number of cells. Each full internal row of $A,P$ has at least $b$ different cells, for instance by varying its word on $Y$ while hitting all of $Z$. Each allowed partial row has at least $b$ cells by the extra label.

Every internal point sees all cells in $P$ with high probability. These columns are still fresh, and the union bound over sources is $O(k2^{-8r})=o(1)$ plus the even smaller regular-cell errors. Internal edges into $S$ are forbidden. This completes the internal successor records.

### Exterior points missing $P$

In addition to $W$, these are exactly the points missing $P$ and hitting $Z$. Call their set $L$. Split $L$ by the nonempty set of $Z$ pieces hit, the word on $Y,W$, and the mark bit. For $i\ge1$ pieces hit the mean of a given cell is within constant factors of
$$
     n2^{-t+i(r-h)/b}=2^{i(r-h)/b}.
$$
Indeed rows outside $W$ have only the nonzero restriction on $P\cup Z$ in those columns, which is automatic after a hit of $Z$. The columns of $W$ are fresh for these rows. Consequently each cell has size at least $k^{\delta}$ with high probability for some $\delta>0$, and the total is $O(2^r)=o(k)$. In this paragraph and below decrease $\delta$ whenever necessary. The identities and sizes of the $L$ cells can be exposed before the internal split. They do not depend on the split of $A,P$.

All sources in $W,L$ hit every cell of $A$ with high probability by their uniform nonzero core words. They miss all cells of $P$. All sources in the internal set and in $W,L$ hit every cell of $L$ with high probability using fresh columns. Their number is $O(k)$ on the stated size events. No edges into the remaining exterior points have yet been used.

### Remaining exterior signatures

The remaining sources hit $A$ and $P$. Conditional on the preceding classifications their words to these two groups are independent uniform nonzero words and their bits into the other exposed pieces are independent fair bits. List signatures by hits on all internal pieces, $W$ and the $L$ cells, subject to hitting $A,P$. If $M$ is the sum of sizes of missed pieces, the signature probability is between constant multiples of $2^{-M}$. Apart from one case treated separately below, we verify that with high probability no possible signature has
$$
             |M-\log_2 n|\le 6\log_2 k.                             \tag{3}
$$

If a nonempty proper selection of the regular cells of $A$ is missed, condition on $L$, the split of $P$, and the identities and cell counts in $U_A$. Among the remaining $A$ points this selection has a binomial total, with both its mean and the complementary mean at least $k^\delta$ on the stated bounds for $|U_A|$. Its maximum atom is $O(k^{-\delta/2})$ by Stirling's estimate at the mode. All other terms in $M$ are fixed. The probability of (3) is therefore $o(1)$. The same argument applies to a proper nonempty selection in $P$. As in [the disjoint proof](DISJOINT_RESERVES.md#bulk-signatures), apply these estimates before requiring any further concentration or successful hits.

Otherwise each regular group is either entirely missed or entirely hit. Missing both costs $2k+O(r)$ before the other misses. Hitting both costs at most $O(r)+|L|=o(k)$ in total. If exactly one regular group is missed and a cell of $L$ is missed, then $M\ge k-O(r)+k^\delta$, above (3).

There is one exception to the use of (3). Suppose exactly one regular group is missed and all of $L$ is hit. For example a source missing $A_1$ may also miss cells of $U_P$. The missed size is then
$$
  k-1-|\text{hit part of }U_A|+|\text{missed part of }U_P|+e,
       \qquad 0\le e\le 1+r+w,
$$
where $e$ is determined by the chosen bits on $x,T,W$. The two small counts could cancel to first order. We instead exclude the two narrower bands
$$
  |M-\log_2 n|\le10\log_2 r
       \quad\text{or}\quad
  |M-(\log_2 n-\log_2 k)|\le10\log_2 r.                              \tag{4}
$$
The selection of hit cells of $U_A$ must be nonempty because the source hits $A$. Its size before imposing typical cell bounds is binomial with mean and variance $\Theta(r)$, independent of the $P$ split and $L$. Its maximum atom is $O(r^{-1/2})$, sufficient for (4). For a miss of $P_1$ the corresponding formula starts with $t-r$ and subtracts the hit part of $U_P$, again a nonempty selection, while adding the missed part of $U_A$. The same estimate works. For either choice $M=k+O(r)$ in this exception. The means of these signatures are at most polynomial in $k$.

### One further round for small exterior cells

Apply (3) outside the exception and (4) inside it, taking a union over a fixed finite number of signatures. Up to fixed factors the conditional expected size of a signature is $n2^{-M}$. Thus each mean is in one of three ranges for all large $r$.

* Below $r^{-9}$ the class is absent with high probability.
* Between $r^9$ and $k/r^9$ call the signature small and let $J$ be the union of all these classes. With high probability each has at least $r^8$ points and $|J|=o(k)$.
* Above $kr^9$ call the signature large. With high probability every such class has at least $kr^8$ points.

The classification uses the means, before sampling the counts. The bounds on actual sizes follow by Markov's inequality and binomial tails. No columns of the remaining exterior points, including $J$, have been used. All internal, $W,L,J$ sources hit every small class with high probability, by the union bound $O(k2^{-r^8})$ on the stated size events.

Split each large class by hits on the small classes. The part hitting all of them retains at least half the original points with high probability, by Markov's inequality for the proportion missing some class. For a nonempty selection of small classes to be missed, write $s$ for their total size. We can simultaneously exclude
$$
                |M+s-\log_2 n|\le6\log_2 k
$$
for each large signature and selection. Indeed, **before** sampling the signature counts and conditional on the data defining their probabilities, $M$ is fixed and $s$ is binomial with mean at least $r^9$ and success probability $o(1)$. Its maximum atom is $O(r^{-9/2})$, enough for the interval of length $O(r)$. This argument precedes imposing concentration on any of the counts.

Now expose signature assignments. The probability of the additional pattern for an individual in a large class is within fixed factors of $2^{-s}$ using fresh columns of $J$. Its parent size is within fixed factors of $n2^{-M}$ with high probability. Consequently each such part is absent or has at least $bk^3$ points with high probability, by the last exclusion and binomial tails. In particular no additional small classes have to be processed.

Both mark bits at $C,CD$ occur abundantly by hitting all of $A,P,L,W,J$, choosing the mark bit and missing or hitting all of $T$. Keep one piece per small class and split each surviving part of a large class into $b$ nearly equal pieces by label order. Every resulting piece of a large class has at least $2k$ points. All sources hit every such piece with high probability using their fresh columns and the bound $O(n2^{-2k})=o(1)$.

All parts now have constant membership and constant sets of successor parts. Projection is a surjective bounded morphism and the required multiplicities hold, including the $b$ separate parts of $Z$. There are only boundedly many parts in terms of the fixed demands. More explicitly, let $N_*$ count candidates that can be completed, allowing any choice of auxiliary labels. The preceding bounds give $\mathbb E N_*\ge c_0\mathbb E N$ with $c_0>0$ independent of $r$, while $N_*^2\le N^2$. Section 3 yields $\Pr(N_*>0)\ge (\mathbb E N_*)^2/\mathbb E N^2$ bounded away from zero given a specified placement and blank set. Applying the specified blank count argument in Section 2 gives the same conclusion for the random frame. A finite union yields one fixed positive image. The proof does not choose which of the possible mixed signatures survive.

## 5. Scope

The [finite audit](../experiments/overlapping_reserves.py) checks the support count and the row factors underlying (2) on small words. It does not check the limiting estimates. The case where the intersection has a full row but an exclusive membership lacks one remains outside the present construction.
