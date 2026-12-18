# Two sufficient conditions for arbitrary row demands

**Hand proofs for review.** In the independent fair directed model including loops, fix any finite number of tests. Write $M$ for the set of tests true at a point and $H$ for the union of the memberships of its successors. A support $T$ lists the pairs $(M,H)$ present. Let $U$ be the union of the membership masks in $T$, here assumed nonempty. In this note $0$ denotes the empty mask. Assume $(0,U)\in T$ and that each $H$ is a union of memberships from $T$. In particular the union of all memberships contained in $H$ is exactly $H$.

Demand a positive integer number of copies of each row in $T$, fixed before taking a limit. A successful construction produces a **fixed finite positive image** with exactly that support and at least those many points in each row. As in the [earlier multiplicity note](COLOUR_CAPACITY.md), call a support free if this works for every fixed demand. The [audit](../experiments/row_sieve.py) implements both criteria. The [next note](TWO_BIT_RULES.md) gives further constructions and a different, complete census for rules that only specify allowed rows.

## 1. Completion and the order of conditioning

A mark is a distinguished point retained as a singleton class. All other classes will have equal memberships within each class, and identical sets of successor classes for all their members. Send each point to its class. The resulting map is a surjective bounded morphism. In particular membership and hit masks agree in the quotient.

Here and in the next note we use the following completion argument. Write $k$ for a large parameter with $\log_2 n=k+O(\log k)$. There are boundedly many active classes with polynomial total size, including a pool $S$ of membership $U$. Other active classes may include auxiliary groups $R$ of membership zero. In this paragraph suppose that the remaining rows, called bulk rows, are independent to the active columns conditional only on hitting $S$. Suppose also that active rows have prescribed hits on active classes except for hits on $R$ to be supplied by fresh columns of size at least $k^\delta$, for some constant $\delta>0$. A union bound gives every required such hit with high probability.

Classify bulk rows by the list of active classes hit. For lists hitting $S$, if $m$ is the total size missed, the conditional probability of a given list is
$$
 2^{-m}\prod_{C\ {\rm hit}}(1-2^{-|C|})/(1-2^{-|S|}).
$$
It is within fixed positive factors of $2^{-m}$. The same estimate holds with finitely many required hits on unions of active classes, provided these are determined by the list and their joint probability is bounded below. Suppose each permitted missed total is separated from $\log_2 n$ by at least $8\log_2 k$. A binomial tail bound or Markov's inequality makes each class either larger than any fixed multiple of $k^3$ or absent, with high probability. There are only boundedly many lists. Split each surviving class evenly for the required number of copies. All vertices hit all the resulting classes with high probability by a union bound on fresh destination columns. Bulk rows have membership zero and see $U$.

A useful way to separate the missed totals is to condition on all groups except one contributing to the missed sum. A binomial variable of variance at least $k^\delta$ has maximum atom $O(k^{-\delta/2})$ by Stirling, so it misses a specified interval of length $O(\log k)$ with probability tending to one. This also applies to multinomial counts summed over selected cells. All splits introduced using independent random labels can be included in the probability space.

We always complete **one specified candidate**, conditional on the constraints defining that candidate. If the candidate count $Y$ satisfies $\mathbb E Y^2=O((\mathbb E Y)^2)$ and the completion probability is bounded below uniformly, the completed count has mean at least a constant times $\mathbb E Y$ and second moment at most $\mathbb E Y^2$. Cauchy–Schwarz gives a positive probability of success. This avoids conditioning on a candidate selected after inspecting the whole frame. All partitions have order bounded in terms of the fixed input. A finite union bound and a subsequence give one fixed positive image.

## 2. A fixed number of marks

Use one mark per demanded copy of each row of **nonzero** membership. Let $r$ be their number. For a word $w$ on the marks, let $M(w)$ be the union of memberships selected by its one bits. Define
$$
 A=\{w:(U,M(w))\in T\},\qquad B=\{w:(0,M(w))\notin T\},
 \qquad a=|A|,\quad b=|B|.
$$

**Criterion I.** The specified demands can be met if $a>b\ge1$. They can also be met when $a=b\ge1$ provided both conditions hold.

* Each mark is essential to at least one of $A,B$. Flipping its bit changes membership in that family for some word.
* Some word of $A\cup B$ is nonzero.

If $B\subseteq A$ for every attainable union and the criterion holds at one copy per row, the support is free. Indeed repetition preserves containment and any strict difference. In the equality case every witness to a bit being essential can leave all other copies of that membership off. A second selected copy would make the bit immaterial to the union. Visibility of a nonzero word also persists. For example if both families contain just the all-zero word the second condition fails, as needed for the kernel obstruction.

### Counting the candidates

Let $q=2^{-k}$ and $n=\lfloor k2^k/b\rfloor$. Choose a $k$-set $C$ with the $r$ ordered marks, and put $S=C\setminus\{\text{marks}\}$. All rows of $C$ avoid $S$. Each mark $i$ hits precisely the marks $j$ with $M_j\subseteq H_i$, so realizes its required hits. Each ordinary row in $S$ chooses a word in $A$ and has membership $U$. Pad words with zeros on $S$. Exterior rows may not meet $C$ in a padded word of $B$. Write $I=\binom nk 2^{-k^2}$. The mean is
$$
 \mu=(k)_r I a^{k-r}(1-bq)^{n-k}
 \sim\frac{k^{r-1/2}}{\sqrt{2\pi}a^r}(a/b)^k,
 \qquad \ln I=(1-\ln b)k+o(k).
$$

Disjoint sets use disjoint columns. For overlap $j$, let $p_j$ be its hypergeometric probability. A shared row saves at most $j$ bits, since we can first generate independent permissible words and require agreement on the common coordinates. Drop the exterior tests inside the union. For each row beyond the union, joint violation has probability at most $\min(bq,b^2q^2 2^j)$. Dividing by the squared mean gives the bound
$$
 p_j2^{j^2}\exp(\min(k,bk2^{j-k})+o(1)).
$$
Errors are uniform since $kbq+nb^2q^2=o(1)$. For $1\le j\le k/2$ the prefactor is at most $(k^2 2^{k/2}/n)^j$. For $j=k-t>k/2$ it equals
$$
 I^{-1}\binom kt\binom{n-k}t2^{-2kt+t^2}
 \le I^{-1}(kn2^{-3k/2})^t.
$$
Thus the sum with $t\ge D$ vanishes for fixed $D>2\log_2 b+2$.

For bounded $t$ count pairs of padded words agreeing on the intersection, separately in the two families. Write these counts as $N_A,N_B$. For each shared ordinary row, at least $j-2r$ of the rows, multiply the bound by $N_A/a^2$. The joint exterior violation probability is exactly $N_B2^{-k-t}$. Each word has at most $2^t$ partners. Putting $\gamma=N_B/(2^t b)$, the logarithmic rate per $k$ is at most
$$
 \ln(b/a)+\ln(N_A/(a2^t))+\gamma-1+o(1).
$$
If $N_A=0$ the pair contributes zero. Otherwise there are finitely many possibilities and the rate is strictly negative except at equality in all three bounds.

Saturation means that every word on either side has every possible extension on the other side's exclusive coordinates. Hence both families there are insensitive to all exclusive coordinates. For $t>0$ this contradicts either forced padding by zero or essentiality of a mark. For $t=0$ both padded families must coincide. At least one position occurs with bit one in a word, forcing at least one second mark to lie among the first marks. Given the first candidate there are only $O(k^{r-1})$ such second candidates, even allowing indistinguishable forced-zero marks. The joint probability is at most the single probability. Their contribution is $O(k^{r-1}/\mu)=o(1)$. This proves concentration.

### Completion

Conditional on one candidate, split $S$ by word. Each piece has linear size in $k$ with high probability. Exterior rows missing $S$ meet the marks in words outside $B$. Each such word has mean $(n-k)q/(1-bq)\sim k/b$. Split each of these groups by independent labels into a fixed number of pieces at least the maximum demand, forming $R$. All have linear size with high probability. Every required exterior hit other than $U$ occurs here, since every required union is realizable by marks.

For missed lists containing any $R$ pieces, condition on the internal split of $S$. A nonempty subsum of the $R$ pieces has a binomial distribution with variance of order $k$, giving the separation of Section 1. With no $R$ missed, the hit on $S$ saves a linear part of $k$. Conditional on the identities of the auxiliary rows the bulk rows are independent conditional on hitting $S$. All columns into $R$ and into the bulk are fresh. Apply Section 1.

## 3. Two growing scales

**Criterion II.** Suppose $0\ne A\subsetneq U$, $(U,A),(A,A)\in T$, and for every nonempty union $L$ of memberships not contained in $A$ we have $(0,A\cup L)\in T$. Then $T$ is free.

This time take distinct singleton marks for **all** demanded copies. Use three sets of marks.

* $V$ has $M\not\subseteq A$.
* $F_0$ has $M\subseteq A$ and $H\subseteq A$.
* $W$ has $M\subseteq A$ and $H\not\subseteq A$.

Between marks prescribe precisely the arrows $i\to j$ for which $M_j\subseteq H_i$. In particular $F_0$ misses $V$, and every member of $W$ must hit $V$. All marks will avoid two unmarked pools $S,G$.

### First count

Take $n=k2^k$. Choose $D=S\cup V$ of size $k$ with $V$ named by vertex order, $v=|V|$. Give $S$ the row $(U,A)$. Prescribe the entire square of $D$ to be zero except for the specified arrows within $V$. Require exactly $t=|F_0|+g$ exterior rows missing $D$, where $g=\lceil\log_2 k\rceil$. These form $F=F_0\cup G$, with $F_0$ again named by order. Give $G$ the row $(A,A)$. Prescribe $V\to F$ and $F_0\to F$ as required, including absence of edges into $G$. This last event has conditional probability $p=2^{-(v+|F_0|)t}$. With $q=2^{-k}$ the mean is
$$
 \binom nk2^{-k^2}\Pr(\operatorname{Bin}(n-k,q)=t)p
 \sim k^t p/(t!\sqrt{2\pi k})\longrightarrow\infty .
$$

The count concentrates by the [small exterior layer argument](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions). A prescribed square with some ones has the same single mass as the zero square, and conflicting prescriptions can only decrease joint masses. For clarity, at overlap $1\le j<k$ discard both extra prescriptions. At most $2t$ rows beyond the union miss either set, with probability $2q-2^j q^2$ per row. Bounding the lower tail by its zero term times $(Ck)^{2t+1}$ gives normalized contribution at most
$$
 p_j2^{j^2}\exp(k2^{j-k}+O((\ln k)^2)).
$$
The two geometric bounds of Section 2 with $I=\exp(k+o(k))$ give a vanishing sum. The diagonal contributes the reciprocal mean. For disjoint sets the starting events use disjoint columns. The two uniform exterior layers are disjoint and avoid the opposite cores except with probability $O((kt+t^2)/n)$. On this exceptional event even the loss $p^{-2}$ is harmless, and otherwise both additional prescriptions use disjoint fresh bits.

### Naming the other marks

Condition on one candidate. For each nonempty subset $J\subseteq V$, consider the exterior rows hitting $D$ exactly in $J$. Their counts have a multinomial law with individual means $k+o(1)$. Require every count to be in $[k+\sqrt k,k+2\sqrt k]$. This has probability bounded below. Indeed for finitely many rare cells with total count $O(k)$ the ratio of their multinomial mass to the product of Poisson masses of the same means is $1+o(1)$ uniformly, by expanding the falling factorial and the remaining cell, with error $O(k^2/n)$. Each interval has positive limiting Poisson mass by the normal limit.

In each cell require just the prescribed number of $W$ marks for $J$ to miss $G$. This has probability bounded below since $k2^{-g}\in[1/2,1]$. Name those marks in order, leaving $R_J$ of size at least $k+\sqrt k-O(1)$ conditioned to hit $G$. The remaining prescriptions $W\to F_0,W\to W,F_0\to W,V\to W$ cost a fixed positive factor. Choosing $W$ has used no bits in columns of $W$. Thus the singleton marks have their required hits, apart from irrelevant zero memberships to be completed later.

### Completing the partition

Split $G$ by the exact vector of bits towards $F_0\cup W$. Each piece has size at least $c\log_2 k$ with high probability, for a fixed $c>0$. The fresh square of $G$ makes every row of $G$ hit every piece of $G$ with high probability. Require all of $S$ to hit $G$, at cost $(1-2^{-g})^{k-v}$ bounded below. Split $S$ and each $R_J$ by the exact bits to $F_0\cup W$ and by the nonempty list of pieces hit in $G$. One can also split by finitely many independent labels. Each permitted cell has expectation at least a constant times $k2^{-g+c\log_2 k}$, so all have size at least $k^\delta$ with high probability for some $\delta>0$. Both $S,G$ see exactly $A$. Each $R_J$ has membership zero and sees $A\cup\bigcup_{j\in J} M_j$, as allowed.

The remaining rows are conditional only on hitting $S$. For a missed list containing a whole $R_J$ the total already exceeds the threshold by order $\sqrt k$. A partial nonempty selection from an $R_J$ has binomial variance at least a constant times $k^\delta$, conditional on group totals, the split of $G$ and all other groups. When none of $R$ is missed, the hit on a piece of $S$ saves at least $k^\delta$ out of $k+O(\log k)$. Apply Section 1. Selection by rows into $D$ and $G$ left the columns of $R$ and of the final bulk fresh.

## 4. Two-test checkpoint

Use bit masks as in [the previous census](COLOUR_CAPACITY.md). For the previous 981 ordered cases, Criterion II holds exactly when $(3,i),(i,i)$ are present for some $i=1,2$. The all-demand test of Criterion I holds precisely when $(3,1),(3,2)$ are present and either $(0,0)$ or $(3,0)$ occurs. These simplifications are checked independently for each entry.

| Method | Ordered | Up to exchange |
|---|---:|---:|
| Only I | 27 | 18 |
| Only II | 356 | 180 |
| Both | 120 | 66 |
| Neither | 478 | 250 |

The [250 entries](../experiments/results/two_test_after_anchors.txt) are an intermediate list. Another 34 ordered supports pass I at one copy per row. That alone does not settle general demands. See [the subsequent census](TWO_BIT_RULES.md) for the next reductions. The general criteria are also tested on examples using three through seven tests.
