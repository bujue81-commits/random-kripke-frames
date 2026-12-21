# Projecting the nested seven-row rule

**Status.** Section 1 is an unconditional [Lean reduction](../RandomKripke/SevenProjection.lean). Section 2 is a **hand proof awaiting independent review**. Its proposed exclusion of `2faf0e6f04000cbe` is outside the [183 formal exclusions](CROSS_PAIRS.md). The other seven-row rule has a [different, positive construction](MARKED_SIX.md).

## 1. The required points

[Pruning](RULE_EXCLUSION.md#3-eight-representatives-reduce-to-five-tables) sends the representative to `0181004100000090`. The three predicates are nested. Partition their union $C$ by exact membership.

| Class | Membership | Possible hit masks |
|---|---:|---|
| $A$ | 7 | 0 |
| $D$ | 6 | 0, 7 |
| $U$ | 4 | 0, 6 |
| exterior | 0 | 4, 7 |

The three predicates in bit order are $A$, $A\cup D$ and $C$. Let $K$ be the set of rows missing $C$. Then $A\subseteq K\subseteq C$. If all of $U$ were in $K$, every vertex outside $K$ would hit $K$. Indeed any hit mask 7 hits $A$, and an exterior row with mask 4 hits $U$. This would make $K$ a kernel. Thus in the absence of a kernel some $t\in U$ hits $v\in D$ (`nested_marks`).

Put $a=|A|$. On `logRegular 1`, $a+1\ge$ `fanWidth 1 n`. Otherwise, for any row $x$ missing $C$ we could request $x\to w\to v$ with $w$ missing $A$. Then $w$ is exterior and must miss $D$, a contradiction. Such an $x$ exists since either $v$ misses $C$ or it hits $A$, whose rows all miss $C$.

Keep $v$ and a list $T$ of $j=\min(2,|U|)$ distinct points of $U$. Thus $j=1$ or $2$. The projected conditions are

1. $A$ misses $A\cup\{v\}\cup T$ and $T$ misses $A$.
2. Any $w$ hit by $A$ and missing $A$ must miss $v$. When $j=1$ it must also hit the unique point of $T$.

Indeed $w$ is exterior, and mask 4 forces a hit of $U$. When $|U|\ge2$ this hit may depend on $w$. For example take masks $(48,3,6,10,20,40)$ in order $A,D,U,U,$ exterior, exterior. No kernel exists and the two exterior vertices hit different singletons of $U$. The [finite check](../experiments/seven_projection.py) includes this example.

Theorem `fair_seven_projection` gives the implication on a common high-probability event for all valuations of the original rule. It is only a necessary condition.

## 2. Bounding the probability of the projection

Fix $A,v,T$ pairwise disjoint, let $q=2^{-a}$ and $m=n-a-j-1$. Condition 1 costs $q^{a+2j+1}$ since exactly $a(a+2j+1)$ distinct bits must vanish. For each of the $m$ remaining vertices $w$, being hit by $A$ and missing $A$ has probability $(1-q)q$. Independently, the probability of failing the required test toward the marks is $\beta_1=3/4$ or $\beta_2=1/2$. The bits for distinct $w$ are disjoint, including the reverse bits from $A$. They are also disjoint from the zeros in condition 1. For the vertices in $A\cup\{v\}\cup T$ the antecedent of condition 2 is false.

A union bound for fixed $a,j$ is therefore

$$
B_{a,j}=\binom na n^{j+1} q^{a+2j+1}
       (1-\beta_j q(1-q))^{n-a-j-1}.
$$

For large $n$ the lower bound on $a$ implies $a\ge 5$ and $n\le 2^{5a/4}$, as in [CrossScale](../RandomKripke/CrossScale.lean). Set $\theta_j=31\beta_j/32$. Replace $\beta_j(1-q)$ by $\theta_j$ and divide out the binomial probability at $a$ with parameter $\theta_j q$. This mass is at most one, so

$$
B_{a,j}\le n^{j+1}q^{2j+1}\theta_j^{-a}(1-\theta_j q)^{-j-1}
\le 2^{j+1}\left(\frac{2^{(1-3j)/4}}{\theta_j}\right)^a.
$$

Both geometric ratios are strictly below one. Equivalently $4(93/128)^4>1$ and $32(31/64)^4>1$. The least allowed $a$ tends to infinity. Summing both tails and adding the exceptional probability in Section 1 gives $o(1)$. By pullback this would also exclude the representative and every subrule on all fixed positive images.

Run `python -X utf8 experiments/verify_seven_projection.py` for the Lean reduction and finite checks. The latter enumerate assignments through three vertices, check the two exterior factors through $a=7$ and check both strict inequalities in rational arithmetic.
