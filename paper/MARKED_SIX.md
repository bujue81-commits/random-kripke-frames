# Two marked six-point images for three local rules

**Status.** Lean checks [the first relation and valuation](../RandomKripke/MarkedSix.lean) and [the second relation with two valuations](../RandomKripke/OuterSix.lean), including transfer given the image hypotheses. The probability arguments in Sections 2–4 and 6–7 are **hand proofs awaiting independent review**. In particular, the premises of `marked_six_transfer` and `outer_six_transfer` remain unformalized.

## 1. The finite witness

In order $x,D,T_0,T_1,R_0,R_1$, row masks use bit zero for the first destination. For one of the [two seven-row reductions](RULE_EXCLUSION.md#3-eight-representatives-reduce-to-five-tables), the data are

| Point | Row mask | Own letters | Hit letters |
|---|---:|---:|---:|
| $x$ | 52 | 5 | 0 |
| $D$ | 61 | 7 | 5 |
| $T_0$ | 60 | 0 | 4 |
| $T_1$ | 61 | 4 | 5 |
| $R_0$ | 62 | 0 | 7 |
| $R_1$ | 63 | 0 | 7 |

For instance, the only successors of $x$ are $T_0,R_0,R_1$. It hits no letter. The five distinct rows set bits $8M+H$ in `2000012000000090`. They all occur in the reduced rule `200001a100000090` and the original `6e0e4fef020a00de`. The same valuation works for any rule containing these five rows. Removing a used row would require further analysis.

Vary three bits $b,l,i\in\{0,1\}$. The first two masks become $60-4\cdot2^b+l$ and $60+i$, respectively. Thus $x$ misses $T_b$, its loop bit is $l$ and the bit from $D$ to $x$ is $i$. The table has $(b,l,i)=(1,0,1)$. Its canonical peripheral code is `0001110111101110011101111`.

## 2. A marked set on every large sample size

Work in the fair model with independent directed bits including loops. Fix the three bits above. Choose the largest positive integer $k$ with $n\ge (11/5) k2^k$. Write $c=n/(k2^k)$. For large $n$,

$$ 2.2\le c<4.4(1+1/k)\le4.5. $$

A candidate is a $k$-set $C$ and a mark $x\in C$. Put $D=C\setminus\{x\}$. Prescribe every bit within $C$. All rows miss $D$, the mark has loop bit $l$, and each row in $D$ has bit $i$ toward $x$. For a vertex $v$ outside $C$, its bit $r$ toward $x$ and whether it hits $D$ assign it to $T_r$ (miss) or $R_r$ (hit). Forbid the event $v\in T_b$ and $x\to v$.

Call a candidate successful when these prescriptions and exclusions hold. A single exterior violation has probability $p=2^{-k-1}$. The tests use disjoint bits for different vertices and are independent of the $k^2$ prescriptions. For the number $X$ of successful candidates, write $I=\binom nk2^{-k^2}$. Then

$$
\mathbb E X=k I(1-p)^{n-k},\qquad
\log I=(1+\log c)k+O(\log k),\qquad
\log\mathbb E X=(1+\log c-c/2)k+O(\log k).
$$

Here logarithms are natural. The error is uniform by Stirling's formula and $k^2/n\to0$. The coefficient of $k$ exceeds $1/4$ throughout the indicated interval. This choice of scale also leaves enough points in the smaller $T$-class for all required hits.

## 3. Overlap estimate

For two marked candidates let $j$ be the intersection size of their sets. The internal prescriptions have joint probability at most $2^{-2k^2+j^2}$ even for different marks. Drop the external tests on the union. Beyond it, a simultaneous violation fixes all outgoing bits to the union and at least one reverse bit, so its probability is at most $2^{-2k+j-1}=p2^{j-k}$. Incompatible specifications contribute zero. Tests for different vertices beyond the union are independent.

The contribution at overlap $j$ to $\mathbb E X^2/(\mathbb E X)^2$ is at most

$$
\pi_j 2^{j^2}
\frac{(1-2p+p2^{j-k})^{n-2k+j}}{(1-p)^{2(n-k)}}
\le
\pi_j 2^{j^2}\exp(np2^{j-k}+o(1)),\qquad
\pi_j=\frac{\binom kj\binom{n-k}{k-j}}{\binom nk}.
$$

The mark choices cancel in the upper bound. The error is uniform since $kp+np^2=o(1)$.

* The $j=0$ contribution is at most $1+o(1)$.
* For $1\le j\le k/2$ the exponential is $1+o(1)$. Use $\pi_j\le\binom kj(k/n)^j$ and sum the geometric bound $(k^2 2^{k/2}/n)^j$.
* For $j>k/2$ put $d=k-j$. Since $k^2-j^2\ge 3kd/2$,
  $\pi_j2^{j^2}\le I^{-1}(kn2^{-3k/2})^d$. The base tends to zero and $I^{-1}e^{np}$ is exponentially small by Section 2. This includes $d=0$.

Thus $\operatorname{Var}X=o((\mathbb E X)^2)$.

## 4. Completion without selecting a candidate in advance

Condition on success of a **fixed** candidate. The exterior class assignments are independent with probabilities

$$
\Pr(T_b)=\frac p{1-p},\qquad
\Pr(T_{1-b})=\frac {2^{-k}}{1-p},\qquad
\Pr(R_0)=\Pr(R_1)=\frac {1/2-2^{-k}}{1-p}.
$$

The smallest mean is at least $1.1k-o(1)$. By the binomial variance bound, all four classes have at least $1.05k$ members with conditional probability tending to one. Given the identities of these classes, every bit with destination outside $C$ and source different from $x$ remains fair and independent. For $x$, the bits toward $T_b$ are forced absent and those toward the other classes remain fresh. This uses the fact that the class labels depend only on bits going **into** $C$.

Every row must hit every exterior class except for the prescribed absence from $x$ to $T_b$. Failure of some required hit has conditional probability at most $4n2^{-1.05k}=o(1)$. The six nonempty classes therefore give exactly the required surjective bounded morphism with high conditional probability.

The expected number of successful candidates failing completion is $o(\mathbb E X)$. Markov's inequality and Section 3 show that a completed candidate exists with probability tending to one. The argument works on the full sequence of sizes. Intersecting the eight events gives simultaneous appearance of all eight targets. This construction is related to the barred case of [Two-test tables](TWO_TEST_TABLES.md), with either bit toward the mark permitted as the barred class.

## 5. A mark outside an independent set

One more target suffices for both the seventeen- and ten-row tables of [the same reduction](RULE_EXCLUSION.md#3-eight-representatives-reduce-to-five-tables). The point order is now $x,A,E,T,R_0,R_1$. For each valuation the last two columns show the membership and hit mask pair $(M,H)$.

| Point | Row mask | Seventeen rows | Ten rows |
|---|---:|---|---|
| $x$ | 62 | $(2,5)$ | $(5,6)$ |
| $A$ | 52 | $(5,0)$ | $(6,0)$ |
| $E$ | 60 | $(0,4)$ | $(0,4)$ |
| $T$ | 63 | $(4,7)$ | $(4,7)$ |
| $R_0$ | 62 | $(0,5)$ | $(0,6)$ |
| $R_1$ | 63 | $(0,7)$ | $(0,7)$ |

The two supports are `00000180002000b0` and `00014080000000d0`. They lie respectively in `00b5018500f100b0` and `0001c1a1000000d0` and in the original representatives `0abf0b8f02fb00ba` and `0e0fcfaf020a00de`. Both valuations pull back along the same map. The canonical peripheral code is `0001110111111110011101111`.

For bits $(r,l,i,b)$ the general row masks are

$$
(62+l,\ 52+i,\ 60+r,\ 62+b,\ 62,\ 63).
$$

Here $r$ is the bit from $E$ to the mark, $l$ the mark's loop, $i$ the bit from $A$ to the mark and $b$ the bit from $T$ to the mark. The table uses $(0,0,0,1)$.

## 6. Count candidates with an exterior mark

Use the same $k,c,p,I$ as in Section 2. Choose an independent $k$-set $A$ and $x\notin A$. Fix the loop at $x$ to $l$ and all bits from $A$ to $x$ to $i$. Forbid any vertex outside $A\cup\{x\}$ missing $A$ with bit $1-r$ toward $x$. A single violation has probability $p$. Denote the number of successful candidates by $Y$. Then

$$
\mathbb E Y=I(n-k)2^{-k-1}(1-p)^{n-k-1}.
$$

The exponential growth rate is again $1+\log c-c/2$. The bits from $x$ to $A$ are left fresh.

Consider two candidates $(A,x),(B,y)$ with $|A\cap B|=j$. Set
$h=[x\in B]+[y\in A]+[x=y]$. The number of common prescribed internal bits is at most $j^2+(j+1)h$. Indeed the two squares meet in $j^2$ bits. A marked column in the other square contributes at most $j$ further bits plus one loop. Equal marks share at most $j$ column bits and their loop. Inconsistent prescriptions only lower the joint probability.

Average $2^{(j+1)h}$ over the marks for fixed $A,B$. Put $s=2^{j+1}$. The two cross-membership indicators are independent, each of probability at most $k/(n-k)$. Equality of marks is disjoint from both cross-memberships and has probability at most $1/(n-k)$. Hence the average is at most

$$
\left(1+\frac{sk}{n-k}\right)^2+\frac{s}{n-k}.
$$

This is bounded uniformly and is $1+o(1)$ at $j=0$.

Drop exterior tests on the union of both candidates including their marks. Beyond it, a simultaneous violation prescribes the outgoing bits to the union of the two sets and the two marks. Its probability is at most $\delta_j=\min(p,2^{-2k+j})$. The second bound allows both marks to lie in the opposite sets. There are at least $n-2k-2$ independent exterior tests. Dividing by $(1-p)^{2(n-k-1)}$ gives an upper factor $\exp(n\delta_j+o(1))$ as in Section 3.

For $j\le k/2$ this exponential is $1+o(1)$. For $j>k/2$ it is at most $\exp(np+o(1))$. Multiplying by $\pi_j 2^{j^2}$ and the mark average just bounded, the same two geometric sums give $\operatorname{Var}Y=o((\mathbb E Y)^2)$.

## 7. Selecting the class missed by the independent set

For a fixed successful candidate assign vertices outside $A\cup\{x\}$ as follows.

* A vertex missing $A$ goes to $E$. Its bit to $x$ must be $r$.
* Among vertices hitting $A$, those with bit $b$ to $x$ and missed by **every** point of $A$ go to $T$.
* All other vertices hitting $A$ go to $R_0$ or $R_1$ according to their bit to $x$.

With $q=2^{-k}$ these assignments are conditionally independent across vertices. Their probabilities in order $E,T,R_b,R_{1-b}$ are

$$
\frac{1}{1-p}\left(p,\ p(1-q),\ \tfrac12(1-q)^2,\ \tfrac12(1-q)\right).
$$

Again the smallest mean is at least $1.1k-o(1)$, so all four sizes exceed $1.05k$ with high probability. Every $A$-row misses $T$. For a fixed $A$-row and a given vertex in $R_b$, the bit from this row is one with probability $1/(2(1-q))$ since the column from $A$ is conditioned to be nonzero. For $E$ and $R_{1-b}$ the bits from $A$ are fair. These columns are independent given the class identities. This suffices for the union bound even though bits within a conditioned column need not be independent.

The remaining rows have fresh bits to all four exterior classes. The mark hits $A$ except with probability $q$. The same bound $4n2^{-1.05k}+q=o(1)$ and the failed-completion argument of Section 4 prove the claimed limit for each of the sixteen targets. In particular the original seventeen- and ten-row representatives are proposed to be simultaneously realizable with probability tending to one.

## 8. Reproduction

Run `python -X utf8 experiments/verify_marked_six.py` to replay the Lean proofs, check the three valuations, enumerate small exterior bit patterns and audit the [new codes](../experiments/results/six_point_mark.csv). Run `python experiments/six_point_audit.py` with NumPy to rebuild the six-point partition. The two families have 8 and 16 distinct codes and are disjoint. Of these, 8 and 11 respectively occur in the [previous list of 334](../experiments/results/six_point_after_mutual.txt). The [remaining 315](../experiments/results/six_point_after_mark.txt) use the hand classification. The finite audit does not prove any probability limit.

## 9. What remains below the four positive representatives

**Finite enumeration.** Run `python -X utf8 experiments/marked_children.py`. For the three reduced rules above and the [23-row rule](SHADOW_FRAMES.md), consider all valuations on the 24 marked targets and the one eight-point target. For a fixed centre, its row determines the union of all letters and a subset of every hit mask. Enumerate the remaining memberships consistent with these constraints, recompute hits and retain the inclusion-minimal supports contained in the rule.

A subrule contains none of these supports exactly when its deleted rows meet all the minimal supports. Take inclusion-minimal such deletion sets to find the maximal subrules still needing a test. Apply [row pruning](RULE_EXCLUSION.md#3-eight-representatives-reduce-to-five-tables) and compare against the list of 183 exclusions, allowing letter permutations. The finite output is

| Starting table | Minimal supports on these targets | Minimal deletion sets | Remaining tables after pruning |
|---|---:|---:|---|
| `00b5018500f100b0` | 4 | 6 | `00150185005100b0`, `00b5010500f100b0`, `00b5018500f10090`, `00b5018500f100a0` |
| `0001c1a1000000d0` | 2 | 6 | `000101a1000000d0`, `0001c121000000d0`, `0001c1a100000090`, `0001c1a1000000c0` |
| `200001a100000090` | 1 | 5 | `2000018100000090`, `200001a100000080` |
| `081d1b8f00513198` | 1 | 5 | `001d1b8f00513198`, `081d1b0f00513198`, `081d1b8f00113198`, `081d1b8f00511198` |

The fourteen entries guide further search. A surviving table need not be realizable, and a positive table can have subrules still requiring analysis. Interpreting all the marked targets as positive uses the hand proofs above. This calculation concerns the four indicated starting tables only.
