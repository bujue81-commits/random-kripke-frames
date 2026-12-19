# A sharp depth bound for disjoint-variable separation in the almost sure logic

**Research draft for independent review.** Choose all $n^2$ bits of a binary relation on $[n]$ independently and fairly, including loops. In either the basic modal language or the language with the universal modality $U$, write $L$ for the formulas whose probability of frame validity tends to one. A valuation may depend on the entire relation. In this note a formula is *realizable* if it holds somewhere under some valuation.

This is a separate proof of the separation sought in [the earlier draft](DISJOINT_WINDOWS.md). It uses neither its rate computation nor the three-level classification. The general probabilistic proof is handwritten. For $a=1$, a separate [Lean proof](../RandomKripke/MarkFivePositive.lean) establishes a positive upper limit for the five-point image probability. See the [integer moment and completion argument](CRAIG_DEPTH.md#completing-a-five-point-image). The lower depth bound is an unconditional [Lean theorem](../RandomKripke/PhaseSeparation.lean).

For a depth-two Craig interpolation counterexample independent of these probability estimates, see [the Lean-verified interpolation argument](CRAIG_DEPTH.md). The depth-three result here concerns disjoint alphabets.

## 1. Results

For every positive odd integer $a$ we construct a formula $\theta_a$. Give different indices disjoint alphabets. The proposed results are the following.

* Each $\theta_a$ is realizable with probability tending to one on a subsequence. For distinct indices, the probability that **both** are realizable on the same frame tends to zero, even allowing different valuations and different worlds.
* Consequently $\neg\theta_a\lor\neg\theta_b\in L$ while neither disjunct belongs to $L$ for $a\ne b$. This is failure of [Halldén completeness](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=147). For $a=1,b=3$ each side uses only **two letters**. In the basic language both have depth three, and depth at most two cannot give such a failure. This sharpness concerns disjoint-variable disjunctions.
* $L$ fails [Craig interpolation for implications](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=144), even allowing a common dummy letter and an interpolant of arbitrary depth. The links give the terminology. We make no priority claim.
* There are explicit finite frames $T_a$ validating $L$ on which $\neg\theta_a$ fails. The probabilities of having $T_a$ as a surjective bounded-morphic image have **all of $[0,1]$** as subsequential limits, separately for each $a$. The same is true of the frame validity probabilities of $\neg\theta_a$.
* The family yields continuum many distinct almost sure logics along subsequences. It also gives continuum many distinct extensions of $L$ with the finite model property. Unrestricted FMP for $L$ remains open here.

The separation itself needs only Sections 2–5 and 8. The Poisson calculation and the fixed finite targets are optional for that result.

## 2. The formulas

Fix odd $a\ge1$. Let $r$ be its binary length and $b=2^r-a$. Make a core colour $P$ and $r$ mark colours $Q_0,\ldots,Q_{r-1}$. Use $\lceil\log_2(r+2)\rceil$ letters to encode them by the mutually exclusive Boolean words for $1,2,\ldots,r+1$ respectively. All remaining codes, including zero, are exterior. Let $Q=\bigvee_i Q_i$. At a point let $w$ denote the integer with bit $i$ equal to the truth value of $\Diamond Q_i$. The expression $w<c$ abbreviates a Boolean formula in these bits.

Require each of $P,Q_0,\ldots,Q_{r-1}$ somewhere, using $E f=\neg U\neg f$. Require the following three rules everywhere by $U$.
$$
\begin{aligned}
 P &\to (\neg\Diamond P\land w<a),\\
 Q &\to \neg\Diamond(P\lor Q),\\
 \neg P\land\neg\Diamond P &\to w<b .
\end{aligned}
$$
Their conjunction with the existence requirements defines $\theta_a$. In the basic version expand $E$ and replace $U$ by $\Box\Box$. Every ordered pair has a two-step path with probability tending to one by [`fair_two_steps`](../RandomKripke/FairTwoSteps.lean). On this event both versions agree everywhere under all valuations. [`fair_localize`](../RandomKripke/AlmostSureFMP.lean) gives the resulting equivalence for almost sure validity. The basic formula has depth three.

For $a=1$ there is a single mark colour. The core has no edges to itself or to the mark, and every exterior point missing the core also misses the mark. For $a=3$ there are two mark colours. A core point cannot hit both. Every exterior point missing the core misses both. In both examples the marks themselves see neither core nor marks.

**Selection lemma.** One vertex of each mark colour suffices. Keep $P$ unchanged and recolour every other mark vertex exterior. Hit words can only decrease, and the demoted marks missed all core and mark points already. The requirements still hold. Conversely, any core and individually selected marks meeting the rules give a valuation by the specified codes.

Thus with $s>r$ the total number of selected points, take an $s$-set $S$, an ordered list of $r$ distinct marks in it, and the remaining $s-r$ points as core. We call this a placement. Read a row only on the columns in $S$.

| Source | Allowed row on $S$ |
|---|---|
| Core | Zero on the core, with any of the $a$ words $0,\dots,a-1$ on marks |
| Mark | All zero |
| Outside $S$ | Anything except the $a$ words zero on the core with mark word $b,\dots,2^r-1$ |

Only columns of $S$ are inspected. Write $D$ for the initial segment of $a$ words and $F$ for the final segment of $a$ words. They correspond by complementing every bit. Each bit of $F$ is essential: otherwise membership would be constant on pairs differing at that bit, making $a$ even. This also holds for $D$. Write $g$ for the size of the group of permutations of the $r$ positions preserving $D$, equivalently $F$. Identify placements differing by this symmetry, so their tests are counted once. The number with a given $S$ is $(s)_r/g$, using falling factorials.

## 3. First moment and the arithmetic obstruction

Let $Y_s$ count successful placements at this size. Put $p=a2^{-s}$ and $\lambda=np$. Independence by rows gives
$$
 \mu_s=\mathbb E Y_s
 =\binom ns\frac{(s)_r}{g}\,2^{-s^2}a^{s-r}(1-p)^{n-s}.
\tag{1}
$$
Let $H(x)=x-1-\ln x$. Since $sp$ is bounded, Stirling gives uniformly for $r<s\le n$
$$
 \mu_s\le C_a s^{r-1/2}\exp[-s H(\lambda/s)].
\tag{2}
$$
Whenever $\lambda/s\to1$ and $s\to\infty$, we have $s^2/n+np^2+sp=o(1)$. Hence
$$
 \mu_s\sim \frac{s^{r-1/2}}{\sqrt{2\pi}\,g a^r}
                  \exp[-sH(\lambda/s)] .
\tag{3}
$$

**Localization.** For any fixed $\epsilon>0$ the probability that any placement succeeds at a size with $|\lambda/s-1|\ge\epsilon$ tends to zero. On this range (2) is summable over $s$, and for each fixed $s$ the expectation tends to zero. Apply dominated convergence to the sum. In particular all relevant sizes satisfy $s/\log_2 n\to1$ since $\log_2 n=s+\log_2 s-\log_2 a+o(1)$ when $\lambda/s\to1$.

If distinct positive odds $a,d$ had simultaneous realizations with positive limsup probability, we could choose growing $n$ with successful sizes $s,t$ satisfying both localization errors tending to zero. Then
$$
                   \frac{a2^t}{d2^s}
   =\frac{na/(s2^s)}{nd/(t2^t)}\frac{s}{t}\longrightarrow1.
$$
But $a2^t$ and $d2^s$ differ by at least $2^{\min(s,t)}$, and the smaller is at most $\max(a,d)2^{\min(s,t)}$. Their ratio stays away from one. This last gap is formalized in `odd_phase_gap`. We have proved joint exclusion, including for separate valuations. The fractional parts of $\log_2(n/\log_2 n)$ at successful sizes approach $-\log_2 a$ modulo one. These phases are dense on the circle: odd integers divided by $2^k$ become dense in $[1,2]$ and the logarithm is continuous.

## 4. A single overlap estimate

Suppose $\lambda/s\to1$. We show that distinct successes whose column sets intersect contribute $o(\mu_s^2)$ to the ordered second moment. This will handle both diverging and bounded means.

Let $j=|S\cap S'|$ and let $p_j$ be its distribution for two independent uniform $s$-sets. Divide each joint probability by the square of the single probability. Disjoint column sets give independent tests. For a pair with $j\ge1$, drop the exterior tests on the symmetric difference, at normalized cost $(1-p)^{-2(s-j)}=1+o(1)$. For every row outside the union, write $q$ for the probability of violating both tests. The total normalized cost from these rows is at most
$$
             \left(\frac{1-2p+q}{(1-p)^2}\right)^{n-2s+j}
                    \le \exp(nq+o(1)).
\tag{4}
$$
Indeed $q\le p$ and $np^2=o(1)$. We have the uniform bounds
$$
        q\le a^2 2^{-2s+j},\qquad
        q\le (1-\delta)p \text{ for distinct placements},\qquad
        \delta=1/(a2^r).
\tag{5}
$$
The first counts pairs of forbidden words. For the second, condition on violation of the first test.

* If the cores differ, pick a point of the second core outside the first. Its bit is fair if outside $S$, and is one with probability at least $1/2$ if a first mark, by upward closure of $F$. A one prevents the second violation.
* If the cores coincide, both forbidden indicators on the union of the mark sets have the same number of satisfying assignments. They are distinct functions. Different mark sets are detected by essentiality, and on the same mark set we identified precisely the permutations preserving $F$. Thus at least one assignment satisfies only the first, out of at most $a2^r$ satisfying the first.

For rows inside the intersection the ratio is at most $2^{j^2}$ in total. On one row, conditioning on the $j$ shared bits can raise the probability of either restriction by at most $2^j$. The other bits of the two restrictions are independent. A second bound, useful near coincidence, is $2^{sj}a^{-j+r}$: in each shared row discard the first inner test, losing $2^s/a$ on a core source and $2^s$ on one of at most $r$ marks.

**Small overlaps.** For $1\le j\le s/2$, (5) gives $nq=o(1)$ uniformly. The normalized contribution is at most
$$
             (1+o(1))\sum_{j=1}^{\lfloor s/2\rfloor}
                         (s^2 2^{s/2}/n)^j=o(1).
$$
Here $p_j\le(s^2/n)^j$ by choosing the common points.

**Larger overlaps.** Put $l=s-j$ and $I_s=\binom ns2^{-s^2}$. We have $\ln I_s=(1-\ln a)s+o(s)$ by Stirling. For $j>s/2$,
$$
 p_j2^{j^2}
 = I_s^{-1}\binom sl\binom{n-s}l2^{-(s+j)l}
 \le I_s^{-1}(sn2^{-3s/2})^l.
$$
Even with the factor $\exp(\lambda+o(1))$ from (4), the sum for $l$ above a sufficiently large constant depending on $a$ vanishes. The base in parentheses is exponentially small.

**Bounded $l$, including $l=0$.** Exclude the identical placement. Combining the second inner bound with (4) and the strict gap in (5), each such $l$ contributes at most
$$
 I_s^{-1}\binom sl\binom{n-s}l2^{-sl}a^{-j+r}
             \exp((1-\delta)\lambda+o(1))
      = \exp(-\delta s+o(s)).
$$
Indeed $n2^{-s}=O(s)$, so the factors involving the replacement of $l$ points cost only a polynomial. The $a^{-j}$ factor cancels the exponential dependence on $\ln a$ in $I_s^{-1}$. This proves the overlap estimate.

## 5. Existence and separation

Choose
$$
 n_s=\left\lfloor\frac{2^s}{a}\left(s+\tfrac12\sqrt{s\ln s}\right)\right\rfloor .
\tag{6}
$$
For $\lambda=s+O(\sqrt{s\ln s})$ we have
$$
        sH(\lambda/s)=\frac{(\lambda-s)^2}{2s}+o(1)
$$
by Taylor's theorem. Thus (3) is of order $s^{r-5/8}$ in (6), diverging even for $r=1$. The second moment is at most $(1+o(1))\mu_s^2+\mu_s$: use Section 4 for overlapping distinct placements, independence for disjoint ones, and $\mu_s$ for identical pairs. Consequently $\Pr(Y_s>0)\to1$.

This proves individual realizability along (6). For every $d\ne a$, realizability of $\theta_d$ along (6) tends to zero by Section 3. In particular each $\neg\theta_a$ has validity probability with liminf zero and limsup one. The pairwise disjunctions are almost surely valid, since their failure requires simultaneous realizability.

## 6. The transition between zero and one

For a real constant $x$, choose instead
$$
 n_s(x)=\left\lfloor\frac{2^s}{a}
       \left(s+\sqrt{s((2r-1)\ln s+2x)}\right)\right\rfloor .
\tag{7}
$$
Only sufficiently large $s$ are used. Now (3) gives $\mu_s\to m_x=e^{-x}/(\sqrt{2\pi}\,g a^r)$. For any $t\ne s$, the ratio $na/(t2^t)$ differs from $na/(s2^s)$ by a factor at most $1/2$ or at least $2$. By localization the probability of any other successful size is $o(1)$.

Here is a direct proof of the zero-count estimate. Index events by $i$, let $X_i$ be their indicators, $\pi_i=\mathbb E X_i$, and let $B_i$ include all indices whose column set meets that of $i$, including $i$. The sum $Z_i=\sum_{j\notin B_i}X_j$ is independent of $X_i$ because their entire column sets are disjoint. With $f(z)=\mathbb E z^{Y_s}$, $0\le z\le1$, we have
$$
 |f'(z)-\mu_s f(z)|
 \le \sum_i\sum_{j\in B_i\setminus\{i\}}\mathbb E[X_iX_j]
     +\sum_i\sum_{j\in B_i}\pi_i\pi_j=o(1).
$$
Indeed in $f'(z)$ use the terms $X_i z^{Y_s-1}$ only when $X_i=1$, and replace the exponent there by $Z_i$. In $\sum_i\pi_i f(z)$ replace $Y_s$ by $Z_i$. Powers in $[0,1]$ differ by at most the number of deleted summands. The replaced quantities agree by independence. The first sum is negligible by Section 4 since $\mu_s$ stays bounded, and the second is at most $\mu_s^2s^2/n$. Integrating the derivative of $e^{-\mu_s z}f(z)$ from zero to one yields
$$
                  \Pr(Y_s=0)=e^{-\mu_s}+o(1).
$$
Therefore $\Pr(\neg\theta_a\text{ valid})\to e^{-m_x}$ in (7). As $x$ varies this fills $(0,1)$, with the endpoints already obtained in Section 5.

## 7. Explicit finite counterframes

A finite frame $T$ is called a positive image here if the probability of a surjective bounded morphism from the random frame onto $T$ has positive limsup. Every such frame validates all of $L$ by pullback, including in the language with $U$. We now give a particular frame $T_a$ for each index and prove that its image probability tends to one in (6) and to $1-e^{-m_x}$ in (7).

### The frame

Use $r$ individual marks, $a$ vertices $P_i$ for $0\le i<a$, and $b$ vertices $E_j$ for $0\le j<b$. Call the $P_i,E_j$ the groups. Add a vertex $V_{w,J}$ for every $r$-bit word $w$ and every set $J$ of **fewer than $a$ groups**. The arrows are precisely these.

* Every vertex sees every $V$ vertex.
* Each mark sees all $E$ vertices and no $P$ vertices or marks.
* Each $P_i$ and $E_j$ sees all $E$ vertices, no $P$ vertices, and the marks indicated by word $i$ and $j$ respectively.
* $V_{w,J}$ sees the marks indicated by $w$ and the groups outside $J$.

Every $V$ sees at least one $P$. The all-hit $V$ is a two-way centre. Thus $T_a$ realizes $\theta_a$ in both languages by colouring the $P_i$ as core, giving each mark its own colour and all other points exterior. Its size is
$$
                  r+2^r+2^r\sum_{j=0}^{a-1}\binom{2^r}{j}.
$$
In particular $|T_1|=5$ and $|T_3|=50$. The [generator](../experiments/phase_separation.py) outputs the full adjacency lists with the witnessing valuations.

### Completion of one specified placement

Condition on a specified successful placement in (6) or (7). On the core split vertices according to their mark word, giving groups $P_i$. Split exterior vertices missing the core by their mark word into $E_j$. Write $V$ for the exterior rows hitting the core. Only columns of $S$ have been used. The core words are independent uniform draws from $D$. Each $E_j$ has probability $2^{-s}/(1-p)$ per exterior row. Thus
$$
 \mathbb E|P_i|=(s-r)/a,\qquad
 \mathbb E|E_j|=(n-s)2^{-s}/(1-p)=\lambda/a+o(1)
$$
and every variance is $O(s)$. In both (6) and (7) we have $\lambda-s\ge c\sqrt{s\ln s}$ for some fixed $c>0$. With probability tending to one the errors in all these counts are $o(\sqrt{s\ln s})$, for example by taking tolerance $\sqrt{s}(\ln s)^{1/4}$. All groups are linear in $s$.

Condition on group identities with these bounds. Each remaining row in $V$ is independently conditioned to hit the core. Its word on the marks is fair. Its arrows into $E$ groups are fresh. Record that word $w$ and the set $J$ of groups it misses. A list missing the entire core is impossible. For any other list, if the total size missed is $M$, its probability is
$$
       \frac{2^{-r-M}}{1-2^{-(s-r)}}\prod_{G\notin J}(1-2^{-|G|}),
$$
where $G$ ranges over groups. There are finitely many lists for fixed $a$.

* For $|J|<a$ we have $M\le(1-1/a)s+o(s)$, and $|V|=n-O(s)$. Every such list has exponentially large expected count and appears more than $s^3$ times with probability tending to one by binomial concentration.
* If $|J|\ge a$ and the core is not missed entirely, the missed groups include at least one $E$ group. Choose $a$ missed groups including such a group. Their total size exceeds $s+c'\sqrt{s\ln s}$ for some $c'>0$. Thus the expected count tends to zero because $n=O(s2^s)$. With high probability none of these lists occurs.

Partition $V$ by the resulting lists. Arrows from marks and groups to the $E$ groups are fresh, as only $V$ rows into $E$ were inspected. With high probability these $O(s)$ sources hit every $E$ group. All arrows into $V$ are still fresh, so every source hits every $V$ piece with high probability by $n2^{-s^3}=o(1)$ and a union bound. All required and forbidden arrows into the other pieces were already recorded. Hence the resulting map to the listed vertices of $T_a$ is onto, and every source hits exactly the successor pieces of its image. This is a bounded morphism.

The completion probability tends to one uniformly for each specified successful placement. No typicality assertion about a placement selected after seeing the entire frame is needed. In (6) the number of successful but incomplete placements has expectation $o(\mu_s)$, whereas $Y_s/\mu_s\to1$ in probability. In (7) the expected number of incomplete successes is $o(1)$. Conversely, any map onto $T_a$ pulls back the global version of $\theta_a$ and so yields a successful placement at some size. Section 6 excluded all other sizes in (7). This proves the stated image limits. To obtain zero as a limit take (6) for any other odd index.

## 8. Logical consequences

### Why depth two is impossible for the disjoint-variable failure

A two-way centre in a frame sees and is seen by every vertex. By [the shallow transfer results](../RandomKripke/DepthTwo.lean), a basic formula of depth at most two belongs to $L$ exactly when it is valid on every frame with a two-way centre. Here is the precise use of the earlier lemmas.

* If the formula is outside $L$, it fails on the countable extension frame by transfer of validities. [`finite_centre_of_base_failure`](../RandomKripke/CentredFiltration.lean) supplies a finite centred counterframe.
* If it fails on any centred frame, filtration retains the failure and a centre on a finite frame. The profile construction retains truth through depth two on the old points and validates every member of $L$, excluding the formula from $L$.

Suppose formulas $u,v$ of depth at most two with disjoint alphabets each fail on some centred frame. Take the direct product with the coordinatewise relation. It has a centre and its projections are surjective bounded morphisms. For the back condition in one coordinate choose the other centre. Pull back both valuations on their respective letters, which is consistent by disjointness. At the pair of failure points both disjuncts fail, so $u\lor v$ is outside $L$ as well. See `depth_two_hallden` in [Lean](../RandomKripke/PhaseSeparation.lean). Together with Sections 2–5 this gives exact minimum **three** for the maximum depth of the two basic disjuncts. This argument does not assert general Craig interpolation through depth two.

### Interpolation

Take $A=\theta_1$ and $B=\theta_3$ and pad each by conjoining the same tautology $z\lor\neg z$ for a fresh letter $z$, obtaining $A',B'$. The implication $A'\to\neg B'$ belongs to $L$. An interpolant $i$ could mention only $z$. On serial frames with $z$ everywhere false such a formula has a constant truth value independent of frame and world. Induct on the formula: both a local diamond and a universal box preserve constants on nonempty serial frames.

If the value is false, $A'\to i$ fails with probability tending to one on the subsequence for $A$. If true, $i\to\neg B'$ does so on the subsequence for $B$. Two-step reachability ensures seriality with high probability. Thus there is no interpolant in either language. [`rare_pair_interpolation`](../RandomKripke/PhaseSeparation.lean) verifies the inference given joint exclusion and individual nonvalidities without a finite-model premise.

### How many logics and frames are needed?

1. **No finite intersection of Halldén-complete extensions.** In any such extension of $L$ at most one of the formulas $\neg\theta_a$ can be absent by the disjunctions. An intersection of finitely many could omit only finitely many. In particular no single Halldén-complete logic describes $L$.
2. **No finite family of rooted frames suffices**, even allowing infinite frames. For any fixed nonnegative $i,j$ and distinct indices the formula $\neg(\Diamond^i\theta_a\land\Diamond^j\theta_d)$ belongs to $L$, by the same simultaneous exclusion. A rooted frame validating $L$ cannot realize both anywhere. Otherwise combine valuations on disjoint alphabets and choose lengths from the root to the two witnesses, taking length zero if needed. Each rooted frame can therefore refute at most one of the infinitely many individual negations. This does not rule out a class with infinitely many finite members.
3. **Continuum many subsequential logics.** For any nonempty set $C$ of positive odd indices take a sequence in $C$ visiting each of them infinitely often. At step $k$ choose a larger order from (6) for that step's index so its realization probability exceeds $1-2^{-k}$ and the probabilities for all other indices among the first $k$ odds are below $2^{-k}$. This is possible by Section 5 for each finite list. Along the resulting increasing sequence $\neg\theta_a$ is almost surely valid precisely for $a\notin C$. Different sets give different logics. Even restricting to sets omitting $1$ gives continuum many proper extensions of $L$.
4. **Continuum many extensions with finite models.** For the same choices $C$ take the logic of the class $\{T_a:a\in C\}$. By Section 7 all these frames validate $L$. Each has a root and refutes its own negation, hence validates the others by item 2. This realizes the same membership choices on the displayed formulas by classes of finite frames. We claim no equality of the full logics from items 3 and 4.

## 9. Reproducing the checks

Run with Python 3.11+ from the repository root. The final command also uses Lean 4.36.0.

```sh
python experiments/phase_separation.py
python experiments/phase_separation.py --basic 3
python experiments/phase_separation.py --global 1
python experiments/phase_separation.py --target 3
python experiments/phase_separation.py --size 9
python experiments/verify_phase_separation.py --replay
```

The [finite audit](../experiments/phase_separation.py) enumerates every two-letter valuation on every three-point relation and compares existence with the row test for indices 1 and 3. It tests the basic translation on two-step relations. On all 65,536 four-point relations it counts successes and ordered pairs exactly and compares against independent row factorizations. In the [output](../experiments/results/phase_separation.json) each `a/s` entry lists the number of placements, the first and second moment numerators with denominator $2^{16}$, and the number of relations with a success. Mark permutations and the strict exterior gap are checked through index 15. Explicit targets through index 7 are evaluated in both languages. A separate search over loop-free candidates for the core and marks checks all 16 pairings of these targets and formulas.

The [formal module](../RandomKripke/PhaseSeparation.lean) proves the lower bound, the arithmetic gap, and the semantic implication for interpolation. Formula encoding, enumeration of placements, the moment estimates, limiting arguments and the construction of the target family are outside the Lean proof. Finite checks help detect errors in these arguments and do not establish the limits.
