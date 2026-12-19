# Two reserve colours and partial hits

**Hand proof for review.** This extends [Reserve Support](RESERVE_SUPPORT.md) to arbitrary exterior deletions for two reserve colours. Only the mark cap and the underlying placement estimates have Lean proofs. The finite audit checks examples.

Require four disjoint nonempty tests $A,B,C,D$. Each member of their union hits exactly $CD$. Every other point hits $A$, with optional hits on $B,C,D$. For each $I\subseteq\{C,D\}$ let $F_I\subseteq\{0,1\}$ specify exactly which mark bits (hits on $B$) occur among exterior points hitting precisely $I$ in the reserve. Every retained row has a fixed positive minimum multiplicity.

**Criterion.** A fixed positive image exists precisely under the following conditions. In all other cases realization probability tends to zero.

* The demand on $B$ is one. Both bits occur for $CD$.
* If $F_\varnothing$ is nonempty, both bits occur for each singleton.
* Otherwise at least one singleton has both bits. The other singleton is unrestricted.

Thus there are $3+4+4-1=10$ feasible exterior masks among 256 at unit demand. The colours are labelled.

See also the [general argument](RESERVE_MASKS.md) for any fixed number of reserve tests, including overlaps. It uses a different construction in the absence of empty-union rows.

## Uniform necessity

Use the [localization proof](RESERVE_ORDER.md#localization-for-the-lower-bound) through the binomial point-mass bound. By the mark cap write $B=\{x\}$. The independent set $S=A\cup B$ has size $k$, the exterior blank set $E=C\cup D$ has size $t$, and $V$ is the remaining set. Ignore the actual reserve partition initially. With high probability we need consider at most three sizes $k$ with $n2^{-k}/k\in[1/2,2]$. At each such size the mean number of successful placements is $O(\sqrt k)$, and at each specified $(k,t)$ it is $O(1)$.

Given a specified success, $t$ is binomial with mean $(n-k)/(2^k-1)$. To obtain $t\le 1.2 k$ uniformly, first narrow the localization interval to $[0.95,1.05]$ by the same summable estimate. Now a binomial upper tail costs $e^{-\Omega(k)}$, beating the placement mean. If some point of $V$ misses all of $E$, we can further restrict to $t\le\log_2 n+K$ at a total error $O(2^{-K})$, by summing $n2^{-t}$ times the bounded mean per size pair. This last estimate requires no condition on the mark bits.

Fix the identity of $E$ given success. Edges to $E$ are fresh. No subset of $E$ of size at most $a=\lfloor(\log_2 k)/2\rfloor$ is hit by all of $S$ except with probability at most
$$
 (a+1)(2k)^a\exp(-k2^{-a}).
$$
This beats every polynomial. Thus each colour must have size greater than $a$ because all of $S$ must hit it. The rows in $V$ have independent fair bits on $x$, independent of their reserve words. For any fixed partition with both colours this large, each mark bit together with hits on both colours occurs with probability bounded below per row. Absence costs $e^{-\Omega(n)}$ even before a union bound over at most $2^t$ partitions.

For a proposed singleton colour $H$ of size $s>a$, the probability per row of either specified bit and hitting precisely $H$ among the two colours is
$$
  2^{-1}(1-2^{-s})2^{-(t-s)}.
$$
For the larger colour $t-s\le0.6k$, so the expected count is exponentially large in $k$, again beating all partitions. When some point misses the reserve, use the stronger cutoff on $t$. The expected count for either colour is then at least $c_K 2^s$. There are at most $(2k)^s$ choices for $H$. Summing $(2k)^s\exp(-c_K2^s)$ over $s>a$ gives a superpolynomially small bound since $2^s/(s\ln(2k))$ diverges uniformly there. We used the cutoff without conditioning the remaining rows on a miss. These bounds survive the placement sum, and then $K$ can tend to infinity. Pullback along any surjective bounded morphism preserves exact rows and lower demands, so exclusion also applies to positive images.

## Sufficiency

When both singleton patterns have both bits, use [the two-colour construction](RESERVE_SUPPORT.md) directly. Otherwise name the full singleton $C$ and the restricted singleton $D$. No exterior row misses both. Set $s=\lfloor k^{1/3}\rfloor$. Given the blank set $E$, assign its first $s$ labels to $D$ and the rest to $C$. This uses no edge into $E$.

**No singleton $D$ row.** Use the upper fluctuation construction for one reserve, with $C$ in place of the entire reserve and $k+\sqrt k\le t\le k+2\sqrt k$. Split $D$ into the same fixed number $L$ of nearly equal pieces as $C$, large enough for the demands. Each old exterior signature is refined by all subsets of the $D$ pieces hit. Each new piece sees all reserve pieces and no core or mark. Require all old pieces and the mark to see every new piece. Every vertex sees all final signature vertices. The old forbidden lists have missing weight at least $k+(\sqrt k-s)/L-O_L(1)$. Allowed lists have weight at most $(1-1/L)k+O_L(\sqrt k)$ even with all new pieces omitted. Thus all refined classes are abundant and forbidden ones absent with high conditional probability.

**Exactly one singleton $D$ bit.** Use [the specified-count construction](RESERVE_SUPPORT.md#a-specified-blank-count) with $k=2^h$, now requiring $t=k+h+s$. The specified-count expectation still tends to $1/(2\pi)$ since $(h+s)^2/k\to0$. The overlap bounds discard the blank counts on intersecting distinct placements and are unchanged. Let $W$ consist of the rows of $V$ missing $C$. Its conditional law in size is $\operatorname{Bin}(n-k-t,1/n)$ since $|C|=k+h$. Require exactly $r$ such points with the prescribed mark bit, taking $r$ large enough for the demands. Their bits to $D$ remain fresh.

Keep the original construction on $A,C,x,W$, including the size deviations on $A,C$. Split $D$ by its words on $W$ into $L=2^r$ pieces. Their sizes are simultaneously asymptotic to $s/L$ in probability by multinomial concentration. Each new piece sees the indicated members of $W$, all reserve pieces and no core or mark. Require all old pieces, the mark and $W$ to see all new pieces. Refine every ordinary signature by every subset of new pieces hit. The original weight gap of at least $\sqrt k$ on either side of $k$ survives the extra missing weight of at most $s$. The conditioning defining $W$ used only edges into $C$ from $V$. The partition of $D$ used edges in the opposite direction into $W$. The bits into $D$ therefore remain independent and fair.

In both constructions the $O(k)$ special sources hit every new piece with high probability by a union bound costing $O_L(k)2^{-\Omega_L(s)}$. All final ordinary classes have superpolynomial size with high probability by the same binomial variance bound as before. Split them for multiplicities and use the unexposed ordinary destination columns to complete the quotient. The new signatures supply exactly both bits for $C$ and $CD$. Only $W$, when present, supplies the singleton $D$ row. The corresponding first and second moment arguments from the original constructions now give positive image probabilities along their respective sequences.

Run `python experiments/reserve_split.py` to enumerate the criterion and check the constructed exact supports for demands one and two on all rows except the mark. This tests neither necessity nor the probability limits.
