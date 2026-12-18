# Recovering the colour of a point from the colours it sees

**Research draft for review.** Sections 1–4 are a hand proof in the independent directed model, including loops. The finite combinatorics of merging and the modal implications are [checked separately in Lean](#5-merging-and-finite-images). The probabilistic input to the latter is explicit. We do not assume a general convergence law.

## 1. Statement

Fix an edge probability $0<p<1$. All ordered edges are independent. Set $\rho=1-p$, $B=1/\rho$ and $L=\log_B n$. A colouring $c$ uses a finite set of labels, with no requirement on their sizes. Write
$$
 T_c(x)=\{c(y):xRy\}.
$$
Call $c$ recoverable if $T_c(x)=T_c(y)$ implies $c(x)=c(y)$. Equivalently, some function $f$ satisfies $c(x)=f(T_c(x))$ at every point. Both the colouring and the function may be chosen **after** seeing the whole random frame.

**Theorem 1.** For any fixed $m$, the probability that there is a nonconstant recoverable colouring with at most $m$ colours is
$$
 O_{m,p}\big(L^{-1/2}(\ln L)^{C_m}\big)
$$
for a finite constant $C_m$. In particular this probability tends to zero. A constant colouring is always recoverable. A specific function $f$ admits a constant solution on a nonempty serial frame exactly when $f(\{i\})=i$ for some colour $i$.

There is also a quantitative obstruction to *approximate* recovery. Let $N_{u,i}$ count points with $T_c=u$ and colour $i$, and $N_u=\sum_i N_{u,i}$. Write
$$
 J(c)=\sum_{u,i:N_{u,i}>0} N_{u,i}\log_2(N_u/N_{u,i}).
$$
This is $n$ times the conditional entropy of the colour given the successor-colour set at a uniformly sampled vertex. It is zero precisely for recoverable colourings.

**Theorem 2.** With probability tending to one, simultaneously for all nonconstant colourings with at most $m$ colours,
$$
 J(c)\ \ge\ \tfrac12\log_2 L-O_{m,p}(\log\log L).
$$
For every fixed $\epsilon>0$ the lower bound $(1/2-\epsilon)\log_2 L$ still holds with high probability for
$m\le\lfloor\tfrac12\log_2\log_2 L\rfloor$.
In particular at least $(1/2-o(1))\log_2 L/\log_2 m$ points must belong to successor patterns occurring in multiple colours for fixed $m\ge2$. This follows by bounding the entropy per such point by $\log_2 m$.

The order $\log L$ can occur with high probability along a subsequence for two colours in the fair model. The leading constant in this lower bound is not claimed optimal.

## 2. A weighted first moment

Use exactly $s$ nonempty colours, indexed by $[s]$, where $2\le s\le m$. Relabelling handles unused colours. A table $w$ assigns to every possible input $u\subseteq[s]$ a distribution $(w_i(u))_{i\in[s]}$. Allow zero entries, and assume every positive entry is at least $L^{-1}$. The table can vary with $n$ and is fixed for the following calculation. Give a colouring weight
$$
 W(c)=\prod_x w_{c(x)}(T_c(x)).
$$
For a specified vector of sizes $k_i>0$ summing to $n$, each row independently has input $u$ with probability
$$
 a_u(k)=\prod_{j\notin u}\rho^{k_j}\prod_{j\in u}(1-\rho^{k_j}).
$$
The inclusion of loops makes this law identical at every source point. Set $q_i(k)=\sum_u a_u(k)w_i(u)$. Summing the expected weight over colourings of these sizes gives exactly
$$
 \frac{n!}{\prod_i k_i!}\prod_i q_i(k)^{k_i}
 =\Pr\{\operatorname{Mult}(n,q(k))=k\}. \tag{1}
$$
The parameters on the right vary with $k$, so the sum of these masses need not be one.

Call a colour small if $k_i\le h=\lceil(6s+6)L\rceil$. The key estimate, uniform in the allowed tables, is
$$
 \mathbb E\sum_{c:\ \min k_i\le h} W(c)
 \le L^{-1/2}\exp\{O_p((s+2^s)\ln((s+2)\ln L))\}. \tag{2}
$$
All estimates below are uniform for $2\le s\le\max(2,\tfrac12\log_2\log_2 L)$ for sufficiently large $L$ and hence eventually cover any fixed $s$.

### Removing the large colours from the parameters

Fix the nonempty set $S$ of small colours. At least one colour is large for large $n$. Modify each row's input by declaring all large colours hit. The probability this changes any of $n$ independent rows is at most $ns\rho^h$. For each size vector this bounds the change of the point mass in (1), by coupling the output draws. There are at most $(n+1)^s$ vectors. Even the sum of all these errors is $o(L^{-2})$.

The modified parameters depend only on $x=(k_i:i\in S)$. Drop the lower bounds on individual large sizes when summing over them, keeping their indices forced hit in the parameters. This bounds the sum for fixed $x$ by a **single** multinomial mass on $S$ and one residual category, with counts $(x,n-\sum x_i)$. Its small probabilities are
$$
 q_i(x)=\sum_{E\subseteq S} w_i([s]\setminus E)
 B^{-s_E(x)}\prod_{j\in S\setminus E}(1-B^{-x_j}),
 \qquad s_E(x)=\sum_{j\in E} x_j. \tag{3}
$$
The residual probability is $1-\sum_{i\in S}q_i(x)$. In (3), $E$ is the set of missed colours.

### Grouping the size vectors

Say $E$ matters if $w_i([s]\setminus E)>0$ for some $i\in S$. There are at most $h^s$ possible vectors $x$. We may discard the following families at total cost $o(L^{-1/2})$, even summing over $S$.

1. Some $q_i(x)>L^2/n$. A binomial of mean above $L^2$ is at most $h$ with probability $\exp(-\Omega(L^2))$, since $h=o(L^2)$.
2. Every relevant $E$ has $s_E>L+(s+5)\log_B L$. Then the probability of seeing even one small output is at most $2^sL^{-s-5}$. Multiplication by $2^sh^s$ still gives $o(L^{-1/2})$. This includes the case of no relevant $E$.

For all remaining vectors, every relevant $E$ has $s_E\ge L-4\log_B L$. Otherwise a single term in (3) exceeds $L^3p^s/n>L^2/n$ since each nonempty destination class is hit with probability at least $p$ and $p^s=L^{-o(1)}$.

Group the remaining vectors according to the following records.

* For each $j\in S$ record $x_j$ exactly up to $6\log_B L$, and a single symbol for larger values.
* For each relevant $E$ record $s_E$ exactly up to $L+(s+5)\log_B L$, and a single symbol for larger values.

The lower bound just proved makes the total number of groups, even including $S$, at most
$$
 2^s\big(C_p(s+2)\ln L\big)^{s+2^s}.
$$
Every nonempty group has at least one **nonempty** $E$ with a common recorded total $b=L+O_p((s+5)\ln L)$. This is where the loss of order $L^{-1/2}$ will arise.

### A common distribution for an entire group

For each recorded relevant term in (3), changing the unrecorded hit factors changes the product by relative error $O(sL^{-6})$. Indeed all such products lie between $(1-L^{-6})^s$ and one. The total of the unrecorded terms per small colour is at most $2^s/(nL^{s+5})$. Since $q_i\le L^2/n$, the oscillation of each small probability within the group is bounded by
$$
 O\big(s/(nL^4)+2^s/(nL^{s+5})\big).
$$
The residual probability oscillates by at most the sum of these bounds. Take the coordinatewise maxima over the group including the residual, and let $A$ be their sum. Then $1\le A\le1+o(1/n)$ uniformly. Normalizing the maxima gives one distribution $q^*$ that dominates every multinomial mass in the group up to the factor $A^n=1+o(1)$. This multiplicative domination avoids summing a pointwise additive error over all vectors in one group.

Under $q^*$, the total count in the recorded $E$ is binomial. The probability of its being exactly $b$ is at most
$$
 \binom nb(b/n)^b(1-b/n)^{n-b}=O(L^{-1/2})
$$
by maximizing over the binomial parameter and applying Stirling, since $b\sim L=o(n)$. Summing over the groups proves (2).

## 3. From the estimate to simultaneous recovery bounds

With high probability every two sets of size $\lceil3L\rceil$ have a directed edge from the first to the second. They may intersect. The union bound is $n^{2a}B^{-a^2}$ for $a=\lceil3L\rceil$. Consequently, if all $s$ classes exceed $h$, at most $s(a-1)$ points miss some colour. Every colour occurs on more than $h-s(a-1)$ points seeing the full set. Thus recovery fails, and even the minority of two colours in that input already contributes more than $\log_2 L$ bits to $J$. This part is uniform over the colourings.

For fixed $s$, a recoverable colouring with a small class contributes one to the sum in (2) for a deterministic table. There are $s^{2^s}$ such tables. Markov and a union bound prove Theorem 1.

For the quantitative statement, restrict attention to a putative colouring with $J\le\tfrac12\log_2 L$. For each occupied input $u$ the empirical row of the table is $N_{u,i}/N_u$. Its positive entries are at least $L^{-1/2}$, since even one occurrence contributes the logarithm of the reciprocal. Choose a most frequent output, breaking ties by index. Every occurrence of another output contributes at least one bit, so there are at most $J$ such occurrences across the whole frame.

Put $\eta=1/\ln L$. Round every positive non-majority probability down to the next power $(1+\eta)^{-j}$ and assign the remainder to the chosen majority output. Leave zeros unchanged, and use a fixed point mass at unoccupied inputs. These tables have positive entries at least $L^{-1}$ for large $L$. There are $O((\ln L)^2)$ possible nonzero powers per entry and at most
$$
 \exp\{O(s2^s\ln((s+2)\ln L))\}
$$
tables in all. The weight under the rounded table is at least $2^{-J}(1+\eta)^{-J}\ge c\,2^{-J}$ for an absolute $c>0$. Rounding the majority probability upwards is important when an input occurs many times.

It follows by Markov applied to the sum of the weights over these tables that for $0\le t\le\tfrac12\log_2 L$ the probability of a nonconstant colouring with $J\le t$ is bounded by
$$
 n^{2a}B^{-a^2}+
 2^t L^{-1/2}\exp\{O_p(m2^m\ln((m+2)\ln L))\}.
$$
For fixed $m$ take $t=\tfrac12\log_2 L-C_{m,p}\log_2\ln L$ with a sufficiently large constant. For the growing bound in Theorem 2 the last exponent is $o(\ln L)$, so one may take $t=(1/2-\epsilon)\log_2 L$ when $0<\epsilon<1/2$. This proves Theorem 2.

### Why this is a bound on information, not on the number of mistakes

In the fair model take $n=k2^k$. By [the small exterior layer estimate](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions) with $t=1$, with high probability there is an independent $k$-set $C$ with exactly one outside point missing $C$. The estimate uses only columns into $C$. Also with high probability every row has out-degree greater than $k$ by a binomial tail bound. Use colours $C,C^c$. All points hit $C^c$. The only mixed input occurs on $k+1$ vertices, of which one is outside $C$. Hence
$$
 J=(k+1)\log_2(k+1)-k\log_2 k=\log_2 L+O(1).
$$
A predictor can make just one mistake. This example gives the order of the minimum of $J$ along these sizes, using the earlier hand estimate.

## 4. Application to the almost sure logic

Specialize to $p=1/2$ and the [local rule reduction](DEPTH_THREE_REDUCTION.md). Write $M(x)$ for the set of true letters at $x$, and $H(x)$ for the set true somewhere among its successors. A Boolean rule $g(M,H)$ is **determined** if every input $H$ permits at most one $M$. Some inputs may permit none.

For a fixed alphabet, colour each point by its full $M$. The set of successor colours determines their union $H$. Therefore every solution of a determined rule is recoverable. By Theorem 1 it must, with high probability, be constant. Almost surely every point has a successor, so in a constant solution $M=H$. Conversely an allowed diagonal pair $(M,M)$ works on every serial frame.

This gives a zero-one decision and a **one-point counterframe** for the corresponding forbidden formula whenever it is outside the almost sure logic. The one-point frame has its loop and validates the entire almost sure logic. For the unrestricted FMP the remaining rules can be required both to have no diagonal pair and to have at least one input allowing multiple outputs. A rule containing a diagonal pair is immediate even without determinism.

### Simultaneous guarded equations of arbitrary depth

Take a finite list of distinct letters and impose everywhere the equations $p_i\leftrightarrow F_i$. Every letter on the right is from this list. Require every occurrence on the right to lie under at least one modality, local or universal. There is no positivity requirement. Let $a$ be any formula in these letters, including modalities. The query is
$$
 U\left(\bigwedge_i(p_i\leftrightarrow F_i)\right)\ \to\ a .
$$
**Claim.** With high probability every solution is constant on the listed letters. Almost sure validity of the query, or of its basic translation replacing $U$ by $\Box\Box$, is equivalent to its validity on the one-point reflexive frame.

Indeed colour a vertex by its letter values and by all subformula values of the right sides. Equality of successor-colour sets determines equality of all local diamonds in this list. Universal boxes are constant throughout the frame. Since each $F_i$ is guarded, their truths agree at two vertices with identical successor-colour sets. The equations give agreement on the letters. Structural induction now gives agreement even on the remaining subformulas. This is a recoverable colouring with a fixed finite number of possible colours, irrespective of the sample size. Apply Theorem 1. On a nonempty serial frame, a constant assignment has the one-point semantics at every point. The basic translation agrees on two-step frames, including the one-point reflexive frame and almost all samples.

Thus erase modalities on the singleton and check the resulting finite Boolean implication. For instance $p\leftrightarrow\neg\Diamond q$ and $q\leftrightarrow\neg\Diamond p$ have just the two opposite constant solutions with high probability. Replacing the second right side by $\Diamond p$ leaves no solution with high probability. The exceptional probability can depend on the system. The result allows any **fixed** finite closed system. The conclusion need not hold with free parameter letters or an unguarded equation such as $p\leftrightarrow p$.

## 5. Merging and finite images

Start a finite nonempty target with one colour per point. At each round recolour by the set of successor colours, assigning one new colour per distinct set. Once two points agree they continue to agree, by induction. Each strict round decreases the number of classes. The stable partition has distinct successor-colour sets on distinct blocks, so its colouring is recoverable. Conversely every recoverable colouring is constant on the merged classes by induction on rounds. Thus merging ends at one block exactly when every recoverable colouring of the target is constant.

A surjective bounded morphism pulls a recoverable colouring back to a recoverable colouring using the same colours. For a fixed finite target whose terminal partition has more than one block, Theorem 1 gives a vanishing image probability for every fixed $p$. In particular the bound here is $O_{D,p}(L^{-1/2}(\ln L)^{C_D})$. This is a necessary condition for positive image probability. Merging to a single block alone gives no positive conclusion.

The [five-point census](../experiments/results/five_point_fair.csv) provides a separate finite comparison in the fair model.

| Terminal blocks | Earlier zero | Earlier one | Earlier oscillating |
|---|---:|---:|---:|
| 1 | 271 | 74 | 4 |
| 2 | 245 | 0 | 0 |
| 3 | 305 | 0 | 0 |
| 4 | 666 | 0 | 0 |
| 5 | 1,479 | 0 | 0 |

Thus the test excludes 2,695 of 3,044 central targets, including 1,216 with repeated initial rows. The census comparison itself does not prove any of the earlier limits.

### Exact logical meaning of the merge test

Here is an additional deterministic observation. On any **nonempty serial frame**, possibly infinite, the following are equivalent.

1. All recoverable finite colourings are constant.
2. All solutions of closed finite guarded systems are constant on their listed letters.
3. The frame validates every guarded query of Section 4 valid on the reflexive singleton, in the language with $U$.

The colouring by subformula values in Section 4 proves the first implication without using randomness. The second uses seriality to transfer constant valuations. For the converse, suppose a nonconstant finite colouring is recovered by $f$. Name colour $i$ by the letter $p_i$. For each subset $J$ of the finite palette let $\delta_J$ specify exactly the input $J$ using all the literals $\Diamond p_j$ or $\neg\Diamond p_j$ according to membership. Use the closed equations
$$
 p_i\ \leftrightarrow\ \bigvee_{J:f(J)=i}\delta_J .
$$
An empty disjunction can be written as $\Diamond p_1\land\neg\Diamond p_1$. The given colouring solves the system under the one-hot valuation. The goal $\bigwedge_i(p_i\to U p_i)$ is valid on the singleton and fails at some point of this solution. Values of $f$ on unused inputs are immaterial. This proves the equivalence. On finite serial frames these conditions say exactly that merging ends at one block.

### A limit of the method on four points

Let $D$ have a two-way centre and three more points $a,b,v$, each seeing exactly the centre and $v$. Its peripheral code is `001001001`. The three peripheral points merge on the first round. The two remaining blocks merge on the next round. Hence this frame validates every singleton-valid guarded query.

Nevertheless its image probability tends to zero. Write $A,B'$ for the nonempty fibres of $a,b$, and $X=A\cup B'$ with size $z$. The entire $X$ square is empty. Each point outside $X$ must either hit both fibres or miss both. If $r=\min(|A|,|B'|)$, the probability a specified outside row misses the smaller and hits the larger is at least $p\rho^r\ge p\rho^{z/2}$. For $z\le3L/2$ the probability of no such row is at most $\exp(-\Omega_p(n^{1/4}))$ against $\exp(O_p(L^2))$ choices of the two fibres. For $z>3L/2$, even an independent set of size $\lceil3L/2\rceil$ is absent with high probability by its first moment. These are necessary tests, so no count of possible assignments to the other two fibres is needed.

In the fair model this separates the above fragment from the entire almost sure theory on finite frames. By the positive-image criterion this $D$ does not validate the full universal almost sure logic. The example is also two-step universal, so localizing its separating formula gives the same distinction in the basic language.

### Exact supports with unspecified edges

The same argument applies before fixing the target. Start with one block per listed row $(M,H)$. For two rows with hit masks $H,K$, a block can be used by both if it contains a membership contained in $H$ and a membership contained in $K$, possibly different ones. For every such block, take the union of **all** its memberships contained in $H$ on the first side, and similarly for $K$ on the second side. A common successor-block set is feasible exactly when these two unions over the usable blocks give $H,K$. Necessity follows by including any common set in the maximal usable list. For sufficiency select all indicated successors on each side. Loops are allowed.

Whenever two rows in different blocks pass that test, merge their blocks and repeat. At termination, in any realization, points seeing the same set of blocks have the same block colour. If two blocks remain and both must occur, this is a nonconstant recoverable colouring. This exclusion also works when more than two blocks remain. For a rule allowing rows to be omitted one must check that the realization uses more than one block, or analyze each block separately.

For the [previous 148 exact supports](../experiments/results/two_test_after_rules.txt) this eliminates `03/1/2/-` and `03/2/1/-`. Each has only one output per hit mask, and the full support requires more than one output. Both are unchanged by exchange of tests. There are now [146 unresolved up to exchange](../experiments/results/two_test_after_recovery.txt), or 277 ordered. The earlier allowed-row census is unchanged. Both of these rules permit $(0,0)$ when viewed as allowed families.

## 6. Scope of verification

* [ColourRecovery](../RandomKripke/ColourRecovery.lean) proves `constant_iff_merged` on every finite frame and preservation under images, without probabilistic assumptions. The theorem `positive_must_merge` takes `recoveryLimit` as input.
* [DeterminedRules](../RandomKripke/DeterminedRules.lean) proves the conditional rule decision and the reduction to branching rules without diagonal pairs. It verifies the positivity of the reflexive singleton unconditionally.
* [GuardedSystems](../RandomKripke/GuardedSystems.lean) proves the guarded reduction for both languages and supplies the one-point counterframe, assuming `recoveryLimit`. This assumption is the fixed-colour qualitative conclusion of Theorem 1 for the fair model. The weighted estimate and entropy statement are hand proofs.
* The [audit](../experiments/colour_recovery.py) checks 252 weighted size-vector identities by direct enumeration, the terminal-colour characterization on all 66,066 nonempty labelled frames through order four, and the five-point comparison. These checks do not establish an asymptotic theorem.

```sh
python experiments/verify_colour_recovery.py --replay
python experiments/colour_recovery.py --target 001001001
python experiments/colour_recovery.py --support '03/2/1/-'
```

The [guarded system solver](../experiments/guarded_systems.py) accepts a list of equations given by a JSON object of right sides and a goal. Use strings for atoms and prefix arrays with `not`, `and`, `or`, `implies`, `iff`, `dia`, `box` and `U`. The solver rejects undefined letters and unguarded occurrences on right sides. It enumerates all Boolean valuations on the reflexive singleton, and reports a countervaluation if one exists. A zero solution count makes the implication valid vacuously.

```sh
python experiments/guarded_systems.py --query '{"equations":{"p":["not",["dia","q"]],"q":["not",["dia","p"]]},"goal":"p"}'
```

This example has two constant solutions. Taking $p$ false and $q$ true refutes the goal on the reflexive singleton. The solver's interpretation of a positive validity result as an almost sure validity uses Theorem 1.
