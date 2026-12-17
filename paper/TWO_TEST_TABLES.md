# One letter and two local tests

**Partial reduction.** In the fair directed model with loops, the remaining question in this fragment reduces to at most **29 explicit support tables**. The reduction includes hand proofs of probability estimates and a [finite enumeration](../experiments/test_assignments_audit.py). This is a sufficient list of cases to resolve. It does not imply that any of them gives a counterexample.

The [completion draft](TWO_TEST_COMPLETION.md) treats all 29 cases below. Its probability estimates are hand arguments. The earlier count is retained as an intermediate checkpoint.

## 1. What the enumeration means

Work with a single letter, arbitrary universal boxes $U$, and at most two distinct local diamond operands, expanding local boxes first. We are looking for a fixed finite frame validating all the almost sure logic and refuting a given formula whenever its failure probability has positive limsup. Use the [finite-image criterion](ALMOST_SURE_FMP.md).

Fix a countervaluation on a serial frame. Take an innermost operand. Every $U$-subformula has a constant truth value on the frame, so this operand is a function of the letter. If nonconstant denote its truth set by $P$. The letter then equals $P$ or its complement. By proper subformula order the other operand has truth set $B=f(P,\Diamond P)$ for one of 16 Boolean functions on this valuation. If the first is constant then so is its hit bit by seriality. We can use the second as $P$ if nonconstant. If both are constant the profile construction works directly, since all rows are serial on both frames. A constant letter is harmless in this last case.

For each point record a membership mask $m=P+2B$ and a hit mask $h=\Diamond P+2\Diamond B$, interpreting truth as 1. Its **support table** is the set of distinct pairs $(m,h)$ present anywhere in the model. We record no multiplicities. A new frame with exactly this table under two sets can reproduce the failure. Assign the letter from the first set with its original polarity. By structural induction all subformula truths are the same at points with the same pair in the two models. For a local diamond use the induction statement on its operand and the hit bit. For $U$ use equality of the supports. Thus $f$ need not be assumed to stay fixed in advance.

Each $f$ permits eight triples $(P,\Diamond P,\Diamond B)$, giving $16(2^8-1)=4080$ nonempty choices before removing duplicates. Equivalently take nonempty subsets of the 16 pairs subject to the functional dependency $(P,\Diamond P)\mapsto B$. Both enumerations give the same **2,400** supports. This count includes impossible tables.

| First applicable check | Tables | Reason |
|---|---:|---|
| Unrealizable | 1,144 | Some hit mask is not a union of present memberships |
| Extension | 968 | A required simultaneous incoming and outgoing pattern is absent |
| Profile | 171 | A fixed image occurs with probability tending to one |
| Kernel | 14 | A nonempty union equals the set of rows missing it |
| Strict inequalities | 39 | A fixed image occurs with probability tending to one |
| Independent set missing every row that misses it | 21 | Probability tends to zero |
| Two disjoint sets missing one another | 4 | Probability tends to zero |
| Marked images | 10 | A fixed image has positive limsup |
| Remaining | 29 | Open in this reduction |

For the extension check let $K$ be the intersection of the hit masks and $M$ the union of memberships. Choose one target for each bit of $M$ and one row missing each bit outside $K$. With high probability there is a vertex attaining all requested outgoing and incoming edges simultaneously, uniformly over all such choices. Indeed there are $O(n^4)$ choices and at least $n-4$ independent attempts with success probability at least $1/16$. Its type has $h=M$ and $m\subseteq K$. The profile check uses the [simultaneous criterion](INDEPENDENT_TESTS.md) on a realization, with all allowed edges $i\to j$ where $m_j\subseteq h_i$. The kernel exclusion uses [the length-one case](../RandomKripke/MissedCycleLimit.lean).

If both memberships depend only on the first bit, all 960 candidate supports are settled by these first four checks. In particular the zero-one law and finite counterframe conclusion hold for a single letter when the local operands contain no local diamonds outside universal boxes. There may be arbitrarily many such operands in this last observation. On a fixed valuation all are empty, full, the letter or its complement. Use the table for the letter and its complement, and preserve constant hits by seriality. The support argument applies by induction.

## 2. A sufficient condition by strict inequalities

This construction works for arbitrary finite mask tables. Let the types be indexed by $i$, with memberships $m_i$ and hit masks $h_i$, all realizable as unions. Write $F=\{(i,j):m_j\not\subseteq h_i\}$. Suppose there are positive real numbers $a_i$ with

$$
\sum_{i,j\in J,\ (i,j)\in F}a_i a_j < \sum_{i\in J}a_i
\qquad(\varnothing\ne J),
$$

and for each union $h$ of memberships for which $(0,h)$ is absent,

$$
\sum_{i:m_i\not\subseteq h}a_i>1.
$$

The finite check uses tenths on a subset of types and verifies the first inequalities on its nonempty subsets. Extend by sufficiently small positive values on all other types. Subsets consisting only of new terms have quadratic left side and linear right side. Perturb slightly so no subset of weights sums to one. Strict inequalities persist.

Set $L=\log_2 n$ and count choices of disjoint groups of sizes $\lfloor a_i L\rfloor$, forcing the rectangles in $F$ empty. Their count concentrates around its mean. For two choices overlapping in $j$ vertices let $u_i$ count the vertices of the first group $i$ lying anywhere in the second choice. The number of common forbidden bits is at most $\sum_{(i,l)\in F}u_i u_l$. For some fixed $\delta>0$ this is at most $(1-\delta)Lj$. Indeed on $0\le x_i\le a_i$ the function

$$
\sum_{(i,l)\in F}x_i x_l-(1-\delta)\sum_i x_i
$$

is separately convex, so its maximum is attained at a corner. Use the first inequalities at all nonzero corners, then put $x_i=u_i/L$. This bound permits mismatched types in the overlap. The fraction of second choices overlapping in $j$ vertices is at most $(C L^2/n)^j$ for $j\ge1$. Multiplying by the shared-bit factor $2^{(1-\delta)Lj}$ and summing gives $o(1)$ for all positive overlaps in the normalized second moment. Disjoint choices are independent.

Given a specified successful choice, with probability tending to one each group row hits every allowed group by a union bound over $O(L)$ rows. Classify all other vertices by the groups missed. For missed weight $w$ the mean size is $\Theta(n^{1-w})$. Thus the classes of weight below one are all larger than $L^3$ with high probability and those above one are absent. A surviving class sees a union $h$ such that $(0,h)$ is present, by the second inequalities. Give it that type. By fresh columns every vertex hits every surviving class with high probability. This gives a fixed finite image realizing the whole table, with the original groups ensuring surjectivity onto its types. The expected number of failed completions is a vanishing fraction of the expected number of choices. Concentration gives existence with high probability.

## 3. Two exclusions

### A set missing its own non-predecessors

Suppose a nonempty independent set $D$ misses every vertex that misses $D$. The audit tries the first test, second test and union for $D$, checking the forced absences using the masks. For $|D|=k$ put $q=2^{-k}$ and $\lambda=nq$. For each outside vertex the prohibited event is missing $D$ and receiving an edge from it. These use disjoint bits for different outside vertices. The mean number is

$$
\binom nk 2^{-k^2}(1-q+q^2)^{n-k}
\le e\, \lambda^k e^{-(1-q)\lambda}/k! .
$$

For large $k$ the factor $(1-q)^{-k}$ is bounded. Put $a=(1-q)\lambda/k$ and use Stirling to bound the term by $C k^{-1/2}\exp[-k(a-1-\ln a)]$. Outside $|a-1|\le k^{-1/3}$ this is summably dominated, and each fixed term tends to zero. For large $k$ the ratio of successive $a$ tends to $1/2$, so at most one growing index is in the window. Its term tends to zero too.

### Disjoint cross absences

Suppose $P,B$ are disjoint nonempty sets, neither sends edges to the other, and all outside rows hit both. Sum over sizes $1\le a\le b$ by symmetry. With $q_i=2^{-i}$ the expected count at these sizes is

$$
\binom na\binom{n-a}b\,2^{-2ab}[(1-q_a)(1-q_b)]^{n-a-b}.
$$

Factor out the point probability $\Pr(\mathrm{Bin}(n-a,q_a)=b)$. The remaining factor is at most $e^2\Pr(\mathrm{Poisson}(nq_b)=a)$ since $(a+b)q_b\le2$. For $b>2\log_2 n$ the Poisson term is at most $n^{-a}/a!$. Sum the binomial masses over $b$ first. For $b\le 2\log_2 n$ and $a<\frac12\log_2 n$ the binomial lower tail is exponentially small in $\sqrt n$.

In the remaining $O((\ln n)^2)$ pairs both sizes are of order $L=\log_2 n$. By binomial and Poisson tail bounds the contribution is negligible unless $|(n-a)q_a-b|$ and $|nq_b-a|$ are at most $L^{2/3}$. Indeed a deviation of that size has cost at most $\exp(-cL^{1/3})$ when means are comparable to $L$, with a stronger bound otherwise. These constraints first give $a,b=L-\log_2 L+O(1)$ and thus $O(1)$ pairs. For them the Poisson mass is $O(L^{-1/2})$ by Stirling. This completes the exclusion.

## 4. Ten cases from marked images

The following two variants share the overlap estimates of [the independent construction](INDEPENDENT_TESTS.md). Write $C=\{x\}\cup D$ with $|C|=k$ and $x$ marked. Three bits, least significant first, prescribe $x\to x$, all edges from $x$ to $D$, and all edges from $D$ to $x$. A zero bit requires absence throughout. The square on $D$ is empty, so $k^2$ entries are fixed in total. Let $T_i$ be the outside vertices missing $D$ and having bit $i$ towards $x$. Use one of the following requirements.

* **Ordinary.** Require $T_1$ empty. Use $c=1$.
* **Barred.** Require $x$ to miss $T_0$. Use $c=2$. In this case both $T_0$ and $T_1$ will be present.

For the high or low choice of sign respectively, take $n=\lfloor c\,2^k(k\pm \frac12\sqrt{k\ln k})\rfloor$. Here “low” describes the size of $T_0$ relative to $k$. Both signs produce images. Write $q=2^{-k}$, $\lambda=nq$, $I=\binom nk 2^{-k^2}$. A specified outside row violates the requirement with probability $q/c$, independently across outside vertices. The mean is $k I (1-q/c)^{n-k}$. It diverges for both signs, by the single-mark estimate when $c=1$, and by $\ln I=(1+\ln 2)k+o(k)$ when $c=2$.

For completeness consider two candidates with overlap $j<k$. Internal constraints can only lower the joint probability compared with two mutually consistent prescriptions, giving the same upper factor $2^{j^2}$. Drop tests in the union. A joint violation beyond it has probability at most $q^2 2^j/c$. In the barred variant the row must miss the union and be hit by at least one specified mark, and these opposite-direction bits are separate from the row test. Thus the normalized overlap bound is
$p_j2^{j^2}\exp((\lambda/c)2^{j-k}+o(1))$,
with $p_j$ as in Section 4 of the independent construction. At $j=0$ this gives at most $1+o(1)$, sufficient even without independence. The same two geometric bounds apply to $1\le j<k$. For the same set with distinct marks, ordinary violations are exclusive. Barred joint violation has probability $q/4$, hence normalized contribution at most $I^{-1}\exp(\lambda/4+o(1))=o(1)$. Identical pairs contribute the reciprocal mean. The count concentrates.

Conditioned on a specified candidate, $|T_0|$ has mean $\lambda/c+o(1)$ and variance $O(k)$, since its outside probability is $(q/c)/(1-q/c)$. In the barred case $|T_1|$ has mean $\lambda+o(1)$ and variance $O(k)$. With high conditional probability $|T_0|$ differs from $k$ in the chosen direction by at least $\frac14\sqrt{k\ln k}$, all present groups have size $\Theta(k)$ and the barred $|T_1|$ exceeds $3k/2$.

The fixed image has points $x,D,T_0$ and, when barred, $T_1$. The remaining exterior points are indexed by their bit towards $x$ and whether they miss $T_0$ (missing it is allowed only for the low sign). Their edges are as follows.

* Towards $x,D$ use the three internal bits, the prescribed $T_i$ behaviours and the exterior bit with a hit to $D$.
* All rows hit all present $T_i$ except the barred $x$ misses $T_0$ and low exterior rows have the specified choice for $T_0$.
* All rows hit every exterior point.

Indeed conditional on the $T_i$ identities, exterior rows hit $D$, their bit to $x$ is fair, and the columns of $T_i$ in those rows are fresh. The high sign makes $n2^{-|T_0|}=o(1)$, the low sign makes it exceed every fixed power of $k$, and $n2^{-|T_1|}=o(1)$ when present. The stated exterior classes all exceed $k^3$ with high probability. The $O(k)$ inner and $T_i$ rows hit their required $T_i$ groups by fresh bits. In particular the barred mark's edges to $T_1$ and to exterior vertices are unconstrained. All required hits on exterior classes follow by fresh columns. This completes a specified candidate with probability tending to one. Concentration and Markov's inequality then give the fixed image along its subsequence.

The ten exact assignments are in `EXAMPLES` in the audit. It constructs each target, assigns $P$ from a bit mask on its vertices and calculates $B=f(P,\Diamond P)$ before checking the support. No classifications from a larger target census are assumed.

## 5. Cases left

A code has four slots for $m=0,1,2,3$ respectively. Each slot lists the $h$ values present, with `-` for an empty slot. For example `03/13/-/0` says that outside rows see neither or both tests, $P$-only rows see the first or both, no $B$-only row occurs, and rows in both sets see neither.

```text
03/13/-/0  13/02/0/-  13/02/02/-  13/2/0/-   13/2/02/-
3/-/0/02   3/-/0/2    3/-/02/02   3/-/02/2   3/0/-/1
3/0/0/1    3/0/02/1   3/0/2/1     3/012/02/- 3/012/2/-
3/02/0/1   3/02/02/-  3/02/02/1   3/02/2/1   3/1/0/02
3/1/0/2    3/1/02/0   3/1/02/02   3/1/02/2   3/1/2/0
3/1/2/02   3/12/02/-  3/2/02/-    3/2/02/1
```

If a formula has failure probability of positive limsup, finitely many choices of support and polarity suffice, so at least one recurs with positive limsup. It would suffice to show for each remaining table that its occurrence has vanishing probability or that some fixed finite frame validating the almost sure logic realizes the table. Failure of the weight search alone gives no exclusion.

Reproduce with `python experiments/test_assignments_audit.py` or the full `python experiments/verify_test_assignments.py --replay`. The finite enumeration is separate from the Lean proofs.
