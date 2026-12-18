# Two disjoint sets of variables and failure of interpolation

For a shorter independent route, see [the odd-index construction](PHASE_SEPARATION.md). It uses two letters per side, proves a sharp depth bound for disjoint-variable separation and avoids the estimates for nested hit sets.

**Research draft.** We use the uniform distribution on all binary relations on $[n]$, including loops. Let $L$ consist of the formulas whose probability of **frame validity** tends to one. Use either the basic modal language or its extension with the universal modality $U$. The following proposed result concerns each of these two logics themselves. It does not assume that either has the finite model property.

**Claim.** There are formulas $\alpha,\beta$ with disjoint propositional variables such that
$$
 \neg\alpha\lor\neg\beta\in L,\qquad
 \neg\alpha\notin L,\qquad \neg\beta\notin L .
\tag{1}
$$
In the basic language the two formulas can have modal depth three. Thus $L$ fails Halldén completeness. The implication $\alpha\to\neg\beta$ witnesses failure of Craig interpolation, even after giving both sides a common dummy variable. This refers to interpolation for implications in the logic, with no restriction on the depth of the interpolant. For terminology see [Kracht, Section 3.7, Craig interpolation](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=144) and [the disjoint-variable condition](https://wwwhomes.uni-bielefeld.de/mkracht/html/tools/book.pdf#page=147). The source is used for definitions only. No priority claim is intended.

The probabilistic input is handwritten. [Lean](../RandomKripke/ThreeLevels.lean) checks the final semantic inference `disjoint_windows` given the incompatibility and individual positive witnesses. Sections 1–3 give the formulas and the probability argument. Section 4 gives an alternative second formula which avoids using a critical equality.

## 1. Two explicit formulas

Use atoms $p,q,r$ for three memberships with binary weights $1,2,4$. Write $R_{m,h}$ for the conjunction of six literals fixing the bits of $p,q,r$ to $m$ and of $\Diamond p,\Diamond q,\Diamond r$ to $h$. Use the list
$$
                    D=\{(0,0),(0,1),(0,7),(6,0),(1,7),(2,7)\}.
$$
For an expression $a$, put $E a=\neg U\neg a$. With two extra letters $s,t$ take disjoint tags $T_1=s\land t$, $T_2=s\land\neg t$, $T_3=\neg s$. Define $N_1(a)=E a$ and $N_j(a)=\bigwedge_{i=1}^j E(a\land T_i)$ for $j=2,3$. Let
$$
 \Phi_{c,d}= U\left(\bigvee_{(m,h)\in D}R_{m,h}\right)
       \land\bigwedge_{(m,h)\in D}N_{b_{m,h}}(R_{m,h}),
$$
where $b_{0,0}=c$, $b_{2,7}=d$, and the other four demands are one. The tags require distinct points within each row. Different rows are disjoint, so any realization of the demands can be tagged consistently. All existence in the argument is over arbitrary valuations on a given frame. No random distribution on valuations is used.

Take $\alpha=\Phi_{1,3}$ and $\beta=\Phi_{2,2}$, renaming all five letters on the second side. For the basic language replace every $U$ by $\Box\Box$ after expanding $E$. On the event that every ordered pair has a path of length two these meanings agree everywhere under every valuation. This event has probability tending to one by [`fair_two_steps`](../RandomKripke/FairTwoSteps.lean). Every positive image also has this property since it has a two-way centre. Thus either reading gives the same probability conclusions and the same truth on the positive witnesses.

## 2. Why the two requirements cannot occur together

Let $A_{c,d}(n)$ be the event that some valuation realizes the prescribed table. With the universal modality this is exactly failure of frame validity of $\neg\Phi_{c,d}$. For a realization let $k$ count points of type $(6,0)$, and put $\ell=n/(k2^k)$. We need the **location** of a successful $k$, in addition to the sign of a maximum.

**Localization.** For $c,d\ge1$ as above, outside an event of probability tending to zero, every realization has $k/\log_2 n\to1$, has $\ell$ in a fixed compact subinterval of $(0,\infty)$, and satisfies
$$
 g_{c,d}(\ell)\ge-o(1),\quad
 g_{c,d}(x)=1+\ln x-(1-2^{-d})x-I_+(1\mid 2^{-c}x),
$$
where $I_+(1\mid y)=-\ln y-1+y$ for $y<1$, and zero otherwise. The last assertion means that for any fixed $\epsilon>0$ the probability of even one realization with $g_{c,d}(\ell)<-\epsilon$ tends to zero.

Here are the details of the specialization of [Sections 2 and 3 of the three-level proof](THREE_LEVELS.md#2-basic-reductions-and-size-bounds). The $(6,0)$ points are the sole suppliers of the third bit. Call them $P$. Precisely the rows hitting $0$ or $1$ miss $P$ and they must also miss all $(2,7)$ points. Denote the $(1,7)$ points by $X$. These alone supply the first bit. The estimate (3) of that proof and a nonempty column missed by all rows missing $P$ give $|k-\log_2 n|\le4\log_2\log_2 n$ and only $O(\log n)$ rows missing $P$. Thus $|X|\ge k-O(\log k)$ by the uniform supplier bound. This part needs no dichotomy for the number of exterior rows.

Choose $c$ points of type $(0,0)$ and $d$ of type $(2,7)$. The $(k+c)\times(k+d)$ rectangle from the core and the first marks to the core and the second marks is zero. Outside these sets a row cannot miss the core and hit a second mark. Also at least $k-O(\log k)$ exterior columns must be missed from the core and the first marks, since $X$ is missed. The two exterior tests use opposite rectangles. With $N=n-k-c-d$, the bound on the expected count at this $k$ is
$$
 \frac{(n)_{k+c+d}}{k!c!d!}\,2^{-(k+c)(k+d)}
 \big(1-(1-2^{-d})2^{-k}\big)^N
 \Pr\{\operatorname{Bin}(N,2^{-k-c})\ge k-O(\log k)\}.
$$
Without the last probability, Stirling confines $\ell$ to a compact interval. Including that probability gives the bound $\exp(k[g_{c,d}(\ell)+o(1)])$ there by a binomial upper tail. The window has only $O(\log k)$ possible sizes. Summing proves localization.

For $(2,2)$ the maximum is exactly zero, attained only at $x=2$. Indeed up to $x=4$ one has $g_{2,2}(x)=2+2\ln(x/2)-x$ and thereafter the function is decreasing. Therefore $\beta$ forces $\ell\to2$. For $(1,3)$ the function increases up to $16/11$ and decreases thereafter. Its values at the two adjacent powers of two are
$$
                g_{1,3}(1)=5/8-\ln 2<0,\qquad
                g_{1,3}(2)=\ln 2-3/4<0.
$$
The strict inequalities follow, for instance, by integrating $1/x$ on $[1,2]$ and bounding it by its midpoint tangent and endpoint chord. Thus $g_{1,3}$ is strictly negative at **every** integral power of two.

If both requirements occur on the same order $n$, possibly with entirely different valuations, let their core sizes be $k_a,k_b$. On the localization events
$$
             \frac{\ell_a}{\ell_b}=\frac{k_b}{k_a}2^{k_b-k_a}.
$$
The ratio $k_b/k_a$ tends to one. Compactness bounds the integer difference. If joint occurrence had limsup probability above zero, choose increasing sizes satisfying the localization estimates with tolerances tending to zero and fix the difference on a subsequence. Then $\ell_a$ would converge to an integral power of two, contradicting its rate bound. Hence
$$
                     \Pr(A_{1,3}(n)\cap A_{2,2}(n))\longrightarrow0.
$$
No independence between the events is asserted. This proves the membership assertion of (1).

## 3. Each requirement separately

For $(1,3)$ take $n=\lfloor(3/2)k2^k\rfloor$. Here $g_{1,3}(3/2)=\ln(9/8)-1/16>0$. For $(2,2)$ take $n=2k2^k$. This is the zero maximum at $\ell=2$. The [second moment estimate (6)](THREE_LEVELS.md#4-existence-at-and-above-zero-rate) applies to both, with $\tau=1$. At the second size the required count $m=\lceil k+\log_2 k\rceil$ leaves a mean number of placements of order $k^2$. Thus in each case the placements exist with high probability along the indicated sizes.

For (1) only a valuation is needed. Given a specified placement, give all $m$ available columns mask $1$, the core mask $6$, the $d$ second marks mask $2$, all other points mask zero. The exterior rows missing the core are linear in $k$ and disjoint from the available columns with high conditional probability. They miss the second marks by the row test. All $d$ second marks hit the core with high probability. All points except the core and the $c$ first marks must hit the $m$ columns. These outgoing bits are fresh given the placement and the column identities, so this last event has probability $(1-2^{-m})^{n-k-c}$, bounded below. In the strict case it tends to one as $m/k>1$ by a fixed margin. This realizes all required rows and permits the tags. The second moment for the initial count bounds that of the count of completed placements. Cauchy–Schwarz gives positive limsup in both cases and convergence to one on the indicated strict subsequence.

For a stronger conclusion, the [finite partition completion](THREE_LEVELS.md#5-turning-the-sets-into-a-fixed-finite-image) supplies positive images witnessing each requirement individually. Reserve atom zero as false. These witnesses meet the two `positiveAtZero` premises in Lean. They need not be the same frame. In particular this separation poses no contradiction to FMP.

One further distinction is visible in the same example. For $(3,1)$ the realization probability tends to one along **all** orders. Choose $k$ maximal with $2k2^k\le n$, so $2\le\ell<4(1+1/k)$. The concave rate has endpoint values $3/4-\ln2$ and $\ln2-1/2$ on $[2,4]$, both positive. On every convergent subsequence of $\ell$ choose fixed $\beta>1$ slightly above one at the limiting rate, giving a uniform positive margin and $m=\lceil\beta k\rceil$. The strict second moment estimates hold with $\ell$ varying in that neighbourhood: the mean is exponentially large, $2^{-c}\ell$ stays strictly below $\beta$ and all constants in the overlap bounds can be chosen uniformly. The direct valuation just given succeeds with probability tending to one. Subsequence compactness proves the assertion. Hence exchanging the demands $1,3$ preserves positive limsup but changes convergence behaviour.

## 4. A two-letter substitute for the second formula

There is a shorter route to (1) if one wishes to check only strict positive rates in the new second moment argument. Keep $\alpha$. On two fresh letters use the same row encoding with just two membership bits and two hit bits. Take the exact support
$$
                       (0,0),\ (0,3),\ (1,0),\ (3,0)
$$
at unit demands. Use $U$ for the disjunction of allowed rows and $E$ on each row individually. This formula $\beta'$ requires no tag letters.

The nonzero memberships form an independent set of size $k$. Mark a point of membership $1$. Every outside row must avoid meeting this independent set in exactly the marked point. The first moment is bounded by
$$
       \binom nk k 2^{-k^2}(1-2^{-k})^{n-k}
       \le C\sqrt k\exp[-k(\ell-1-\ln\ell)] .
$$
Thus $\beta'$ forces $\ell\to1$: away from any neighbourhood of one this is summable in $k$, and every fixed term tends to zero. The identical ratio argument in Section 2 proves incompatibility with $\alpha$.

Conversely the [one-mark construction](INDEPENDENT_TESTS.md#4-counting-the-unique-omission) concentrates at $n=\lfloor2^k(k+\frac12\sqrt{k\ln k})\rfloor$. Give the marked point membership $1$ and the remaining core points membership $3$. Conditional on a specified success there are with high probability both exterior rows missing the whole core and exterior rows hitting its unmarked part. The former have binomial count with mean asymptotic to $k$. This proves positive limsup by the same second moment argument. A positive image follows from the [one-omission partition](INDEPENDENT_TESTS.md#5-building-a-fixed-image-from-the-marked-set). Thus five letters versus two suffice even without the critical construction.

## 5. Interpolation

Let $z$ be fresh and $T=z\lor\neg z$. Put $a=\alpha\land T$, $b=\beta\land T$. We have $a\to\neg b\in L$. The only shared variable is $z$. If $i$ interpolated the implication, both $a\to i$ and $i\to\neg b$ would be in $L$, and $i$ could use only $z$.

On every nonempty serial frame with $z$ everywhere false, $i$ has the same constant truth value, independent of world and frame. This follows by induction: negation and conjunction act on constants, and either modality preserves the constant. Seriality supplies a successor for a true diamond, and nonemptiness handles the universal modality. This reasoning allows Boolean constants and arbitrary nesting.

If this constant is false, $a\to i$ fails on the positive witness for $\alpha$. If it is true, $i\to\neg b$ fails on that for $\beta$. Both witnesses are serial and validate the whole almost sure logic. This contradicts interpolation in either language, even if a universal modality were allowed in the interpolant for the basic pair. Equivalently one may use the positive-limsup events of Section 3 directly, intersecting them with the high-probability two-step event and assigning $z$ false. This latter proof does not require the partition construction. Replacing $\beta$ by $\beta'$ works verbatim.

## 6. Reproduction and scope of verification

From the repository root run

```sh
python experiments/three_levels.py --windows basic
python experiments/three_levels.py --windows global
python experiments/three_levels.py
python experiments/verify_three_levels.py --replay
```

The first two commands print JSON with keys `A` and `B` for $\alpha,\beta$ in prefix syntax. They are stand-alone formulas without an implicit guard. The tests check disjoint alphabets and depths, recover the requested multiplicities through the guarded search, and verify the rational terms in six rate evaluations. The [Lean file](../RandomKripke/ThreeLevels.lean) proves the constant-value lemma and the implication from joint exclusion and two positive witnesses to the failures of individual validity and of interpolation over the dummy letter. The identification of the concrete formula pair with those hypotheses, the probabilistic estimates and the translation to the basic language are mathematical arguments above. The finite computations do not certify those steps.
