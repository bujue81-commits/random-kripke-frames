# Overlapping sets with no edges between them

**Unconditional Lean theorem.** In the directed fair model, all $n^2$ bits including loops are independent. With probability tending to one, there are no nonempty sets $A,B$ such that

* both $A\times B$ and $B\times A$ are empty of edges,
* every vertex outside $A\cup B$ hits both sets.

The sets may overlap. See [`fair_no_cross_pair`](../RandomKripke/CrossLimit.lean). With $U$ the universal modality and $E$ its dual, this gives

$$
\neg\bigl(Ep\land Eq\land U((p\to\neg\Diamond q)\land
(q\to\neg\Diamond p)\land
((\neg p\land\neg q)\to(\Diamond p\land\Diamond q)))\bigr).
$$

Both this formula and the basic translation expanding $E$ by duality and replacing $U$ by $\Box\Box$ are almost surely valid ([`fair_cross_formula`](../RandomKripke/CrossExclusion.lean)). The theorem concerns exterior hits of **both** sets. Allowing an exterior point to miss both would change the problem.

## 1. A lower bound on the smaller size

The following is the integer proof in probability notation. The [earlier hand argument](RULE_EXCLUSION.md#4-cross-absences-with-overlap) uses an upper cutoff and a Poisson estimate. Here the sums run over all sizes.

By symmetry write $a=|A|\le b=|B|$, $z=|A\cap B|$, $x=a-z$, $y=b-z$ and $c=n-a-y$. Equal sets give a kernel, and the disjoint case follows from [the disjoint-pair theorem](../RandomKripke/LooseCycleLimit.lean). Thus we may take $z,y\ge1$ and $0\le x\le y$.

Put $\ell=\lfloor\log_2 n\rfloor$ and $h=\lfloor\log_2\ell\rfloor$. On the usual extension event `logRegular 1`,
$a\ge \ell-2h-8$. Indeed choose $u\in A$ and $v\in B\setminus A$. If $a$ were smaller, we could request $u\to w\to v$ and $w$ missing $A$. The first edge excludes $w\in B$ and the second excludes $w\in A$. This contradicts the exterior condition.

Fix a positive integer $D$. For $n\ge 2^{2^{40+D}}$ the [scale bounds](../RandomKripke/CrossScale.lean) give

$$
a\ge1280,\quad D\le a,\quad n\le2^{a+\lfloor a/4\rfloor},
\qquad 8Fa\le2^{\lfloor a/4\rfloor},\quad F=Da(a+1)^2.
$$

This very coarse threshold concerns the counting bound on regular samples. The probabilities of the exceptional events are handled separately.

## 2. Count new points of the second set

Let $E_{a,z,y}$ denote the expected number of ordered pairs of these sizes with the two required properties, before restricting to regular samples. There are $\binom na\binom az\binom{n-a}y$ choices. We can replace the last factor by $\binom ny$. The three disjoint rectangles
$A\times B$, $(B\setminus A)\times A$ and $(A\cap B)\times(A\setminus B)$ force

$$N=ab+ay+zx=2ab-z^2$$

zeros. Put $p_j=2^j-1$. Each exterior row hits both sets with probability
$(p_ap_b+2^z-1)/(2^a2^b)$ by inclusion-exclusion. [CrossCount](../RandomKripke/CrossCount.lean) uses the upper bound obtained by dropping the $-1$, or just counts hits of $A$. These row bits and the forced zeros are disjoint.

Use the binomial mass

$$ w_j(i)=\binom ni\frac{p_j^{\,n-i}}{(2^j)^n},\qquad \sum_{i=0}^n w_j(i)=1. $$

**Small overlap, $z\le x$.** The scale bounds give $2c2^z\le p_ap_b$. Consequently
$(p_ap_b+2^z)^c\le2(p_ap_b)^c$ by the geometric bound on the binomial expansion. Similarly
$(2^a)^a\le2p_a^a$ and $(2^b)^y\le2p_b^y$. Using $n=a+y+c$ gives

$$
E_{a,z,y}\le 8\binom az 2^{-zx} w_b(a) w_a(y).
$$

Here $8F\binom az\le2^{zx}$ by $\binom az\le a^z$, $x\ge a/2$ and the scale bounds. Drop $w_b(a)\le1$. The remaining bound $FE_{a,z,y}\le w_a(y)$ sums to at most one over $y$, since $a$ stays fixed even as $b=z+y$ varies.

**Large overlap, $x\le z$.** It suffices to require that exterior rows hit $A$. Now
$N=a^2+(a+z)y+x(y-x)\ge a^2+(a+z)y$.
Extending the exponent $c$ of $1-2^{-a}$ to $n-a=c+y$ costs at most $2^y$. Hence

$$
E_{a,z,y}\le w_a(a)\binom az\binom ny 2^{y-(a+z)y}.
$$

Use $\binom az=\binom ax\le a^y$, $\binom ny\le n^y$, $y(y+1)\le4^y$ and $8Fan\le2^{a+z}$. Since $y\ge1$, these give $F y(y+1) E_{a,z,y}\le1$. Again $\sum_y FE_{a,z,y}\le1$, now by telescoping. The case $x=0$ is included.

## 3. Sum and apply the result

For each $a,z$ choose one of these [two bounds](../RandomKripke/CrossRatio.lean). At most $a+1$ choices of $z$ leave a bound $1/(Da(a+1))$ for fixed $a$. A [second telescoping sum](../RandomKripke/CrossSum.lean) over positive $a$ bounds the probability of finding a pair in the indicated range by $1/D$. The [limit proof](../RandomKripke/CrossLimit.lean) combines this with the three regularity events. The Lean implementation multiplies out denominators and counts finite binary words throughout.

Together with [the nine-row reduction](RULE_EXCLUSION.md#3-eight-representatives-reduce-to-five-tables), this excludes four more representatives. [`fair_excluded_with_cross` and `excluded_with_cross_no_image`](../RandomKripke/CrossExclusion.lean) cover all 183 codes and all their subrules simultaneously on typical samples, and exclude each such rule on every fixed positive image. The number of distinct labelled subrules after closing under permutations is a separate [finite computation](../experiments/cross_exclusion.py).

Run `python -X utf8 experiments/verify_cross.py` to replay the proofs and both finite audits.
