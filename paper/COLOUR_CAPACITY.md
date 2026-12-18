# Arbitrarily many letters and two comparable test sets

**Research draft.** The [Lean module](../RandomKripke/ColourCapacity.lean) proves the reduction assuming a coloured support principle. The probability arguments establishing the principle in the ranges below are hand proofs. The [audit](../experiments/colour_capacity.py) checks the finite partition and implements a decision procedure. Independent review of the estimates and constructions is needed.

**Later results.** The [depth-three reduction](DEPTH_THREE_REDUCTION.md) also proves necessity of the unrestricted coloured principle across all finite test counts. The [general row constructions](ROW_CONSTRUCTIONS.md) and [two-letter rule draft](TWO_BIT_RULES.md) extend the census below. The 514 cases in Section 7 are an intermediate checkpoint.

## 1. Claim

All ordered pairs of a labelled $n$-point frame, including loops, are independent fair bits. Let $A$ be the set of formulas valid with probability tending to one, quantifying over all valuations and points. Use Booleans, local diamond and universal box $U$. Expand local boxes by duality first. Fix two operands $p,q$ and a formula $a$ in which the only local diamond operands are among $p,q$, including any local operands inside $p,q$ themselves. There is **no bound on the number of propositional letters**.

In a valuation let $P,Q$ be the two truth sets. Call a pair covered when at least one condition holds.

1. The sets are comparable by inclusion in either direction.
2. Some point outside their union hits exactly one of them by a single step.

Both are expressible without adding another local operand. For example, one direction of inclusion is $U(p\to q)$. The second condition quantifies existentially over points satisfying $\neg p\land\neg q$ and the exclusive or of $\Diamond p,\Diamond q$.

**Claim.** If failures of $a$ under the covered condition have positive limsup probability, there is a fixed finite frame $D$ refuting $a$, validating all of $A$ and satisfying
$\limsup_n\Pr(G_n\twoheadrightarrow D)>0$.
Here the arrow is a surjective bounded morphism. The same holds if we require just one of the two conditions or a specified inclusion direction, and the finite countervaluation can retain the condition. In particular this gives the finite model property relative to $A$ and a decision procedure for
$$
 U(p\to q)\to a.
$$
It also applies directly to formulas whose failures necessarily have comparable tests, for instance when $q=p\lor b$. The letter bound and the requirement that the tested union have no internal edges from earlier results are both absent. The 748-point estimate of [the one-letter note](TWO_TEST_COMPLETION.md) is not asserted for this larger fragment.

## 2. The role of repeated rows

As before a row is $(m,h)$, with $m=1_P+2\cdot1_Q$ and $h=1_{\Diamond P}+2\cdot1_{\Diamond Q}$. A support is the set of rows present. A code `03/0/2/-` gives, in the four positions $m=0,1,2,3$, the lists of present hits. A dash is an empty position.

Given an exact support, demand a fixed positive integer number of points of each present row. These are **lower bounds**. They need not cap the sizes of fibres of a bounded morphism. Write “positive image” for a fixed finite target of positive image limsup. We use three conclusions.

* **Free.** Every fixed list of demands can be met on a positive image having exactly this support.
* **Singleton.** One specified row admits only one copy outside an event of probability tending to zero. Every list asking for one copy there and arbitrary fixed numbers elsewhere can be met on a positive image.
* **Zero.** The probability of the support tends to zero.

For the implication to modal formulas give each point a colour, for example its vector of letter truths. To reproduce a coloured support ask for one point per distinct colour occurring on each row. On the new frame copy each required colour and use any permitted colour on surplus points of the same row. By induction all subformula truths at corresponding coloured rows agree. For a diamond the induction statement on the operand identifies its truth set with the indicated membership column. At $U$ the two directions of support coverage are used.

Equivalently one can colour by truth values of all subformulas, as in `supplied_failure`. For each fixed bound on the number of colours, finitely many supports and demands occur. Outside a single negligible event every relevant support and demand can therefore be transferred to a positive image. This gives `colouredPrinciple`. Theorems `coloured_capacity`, `capacity_fmp`, `guarded_pair_fmp` and `covered_pair_fmp` formalize the logical implication, using validity transfer to positive images. The restriction may also be included in the tested formula to retain it on the target.

Conversely, any coloured support is definable with these two tests and extra letters by taking $p,q$ themselves as propositional letters. Specify each row and colour by literals in the membership bits, their diamonds and the colour letters. Require all specified combinations to occur and no others, using $U$ and its dual. Thus allowing extra letters makes the number of copies a genuine part of the problem.

### Census

The [first sieve](TWO_TEST_TABLES.md) works on arbitrary two-column supports without the one-letter functional dependency. The extension, kernel, miss and cross exclusions use no letter restriction. The profile and strict constructions are free. For the profile construction keep as many old points as requested and use every edge allowed by the hit masks. For the strict construction duplicate types. Give one representative the previous positive weight and make all additional weights sufficiently small. Strictness persists on subsets meeting old positive types, and on other nonempty subsets the quadratic cost is dominated by the linear term. The exterior test only improves. The final weights can again avoid all unit subsums.

| Domain | Total | Zero | Free | Singleton | Unclassified |
|---|---:|---:|---:|---:|---:|
| Comparable by inclusion | 7,935 | 7,532 | 399 | 4 | 0 |
| A separating point outside | 49,152 | 27,454 | 21,690 | 8 | 0 |
| Union of these domains | 51,135 | 29,250 | 21,873 | 12 | 0 |
| All nonempty two-column supports | 65,535 | 36,587 | 27,955 | 12 | 981 |

The first two domains overlap. Counts refer to candidate tables including unrealizable ones. No claim about the frequency of formulas follows from the fractions in this table.

## 3. The remaining covered cases

After the first sieve, order the columns so that $P\subseteq Q$ when comparable, and otherwise so that an outside row hits $P$ alone. Write $X=P\setminus Q$, $Z=P\cap Q$, $Y=Q\setminus P$, $O$ for the exterior of the union. In this section exterior to the **union** means $O$, whereas exterior to $P$ alone includes $Y$.

The finite enumeration leaves 331 cases in the covered domain up to interchange. Its assertions check all the following hypotheses.

* $P,Y$ are nonempty. All rows of $P$ miss $P$, hence $P$ is independent. Their hit masks are drawn from $\{0,2\}$.
* If $X$ is empty the hit set of $O$ is $03$ or $3$. Otherwise it is $013$ or $13$. Thus every possible mask hitting $P$ occurs in $O$. No $O$ row has mask 2.
* Put $F=\{v\notin P:v\text{ misses }P\}$. At least one type of $F$ is required. It can consist of rows $O_0,Y_0,Y_2$, where subscripts denote hits. The other $Y$ types are $Y_1,Y_3$. With $X$ empty, $Y_1$ is impossible.

Let $H$ denote the union of the **lists** of hit masks occurring on $X$ and $Z$. Thus $H=02$ means that both kinds of row occur in $P$, without requiring both kinds in each part. In the following table use the first applicable line for each $H$.

| $H$ | Additional condition | Cases | Result |
|---|---|---:|---|
| 0 | Some $Y$ misses $P$, multiple $Y$ types | 24 | Zero |
| 0 | Some $Y$ misses $P$, one $Y$ type | 6 | Singleton on that $Y$ row |
| 0 | All $Y$ hit $P$ | 7 | Free |
| 02 | Any | 229 | Free |
| 2 | Some $Y$ hits $P$ | 48 | Free |
| 2 | No $Y$ hits $P$, $Y_2$ present | 11 | Free |
| 2 | Only $Y_0$, with $O_0$ | 3 | Free |
| 2 | Only $Y_0$, without $O_0$ | 3 | Zero |

The last line is the [two independent layers exclusion](TWO_TEST_COMPLETION.md#2-four-exclusions), with first layer $P$ and second layer $Y$. In all constructions fix an arbitrary demand bound $b\ge1$. We may require at least $b$ points on every free row.

### When the only possible copy is a singleton

Suppose $H=0$. All of $P$ misses $Y$. If some $y$ of $Y$ misses $P$ and there is a second $z$ in $Y$, count just $P,y,z$. Write $k=|P|$, $q_k=2^{-k}$, $\lambda=nq_k$. For any further vertex missing $P$ but hitting $y$ or $z$, that vertex must be in $Y$ since $O_2$ is absent. Hence it must receive no arrow from $P$. The probability of a violation is $\tfrac34 q_k(1-q_k)$, independently over these vertices. The independent square and the three required bundles $P\to y$, $P\to z$, $y\to P$ of absent edges are disjoint from these tests. The first moment is at most
$$
 \binom nk n^2 2^{-k^2} q_k^3
 (1-\tfrac34 q_k(1-q_k))^{n-k-2}
 \le C 2^{-k}\lambda^{k+2}e^{-3(1-q_k)\lambda/4}/k!.
$$
As in [the two distinguished points bound](TWO_TEST_COMPLETION.md#2-four-exclusions), this is bounded by $C'(k+2)^2(2/3)^k$, and each fixed term vanishes. Thus two $Y$ points are excluded with high probability in this case.

When there is just one $y$, its loop determines whether it is $Y_0$ or $Y_2$. The sieve leaves $O_0$ present. Use the single-mark instance of [the independent-union construction](INDEPENDENT_TESTS.md#4-counting-the-unique-omission) with core $C=P\cup\{y\}$ and forbidden outside neighbourhood $\{y\}$. Set the marked loop as required, prescribing all other internal entries zero. The mean is unchanged, and shared internal prescriptions can only reduce the overlap bound when inconsistent. For different marks of the same set the forbidden patterns are exclusive. Thus the same concentration holds at the high subsequence there.

To spell out the image, write $h=|C|$ and use $n=\lfloor2^h(h+\tfrac12\sqrt{h\ln h})\rfloor$. Outside rows missing all of $C$ form $O_0$, of size $h+\Theta(\sqrt{h\ln h})$ with high conditional probability. Partition $P$ evenly into fixed numbers of pieces for the required $X,Z$ labels, and $O_0$ into at least $b$ even pieces. All active rows and $O_0$ rows hit every $O_0$ piece with high probability. The remaining rows hit $P$. Classify them by exact hits on the pieces and the mark. Give the pieces of each block equal weights summing to one within their block. A signature of missed weight below one is abundant and one above one is absent. At equality a possible signature must miss a positive fraction of $O_0$, so it too is absent by the excess over $h$. The details are [the two-block threshold argument](INDEPENDENT_TESTS.md#5-building-a-fixed-image-from-the-marked-set). All required exterior hits occur, including a hit only on $P$ when $X$ is present, by choosing all $O_0$ pieces hit. Split abundant classes as needed. All rows hit all these final classes by fresh columns.

## 4. A counting lemma for the remaining constructions

Take $n=k2^k$ and prescribe an independent $k$-set $P$. Require exactly $t$ outside rows missing $P$, forming $F$, with $1\le t=O(\log k)$. The value of $t$ may be fixed. The expected number of such sets is
$$
 \mu_t=\binom nk2^{-k^2}\Pr(\mathrm{Bin}(n-k,2^{-k})=t)
 \sim\frac{k^t}{t!\sqrt{2\pi k}}.
$$
This follows directly by Stirling and $t^2/n=o(1)$.

We will sometimes impose an additional event $B$ on the square of $F$ and the rectangle $P\to F$ only. Suppose the conditional probability $p_B$ is the same for all choices of $P,F$ of the specified sizes, is at least $\exp(-O((\ln k)^2))$, and $\mu_t p_B\to\infty$. Then the count satisfying $B$ concentrates around its mean. In particular $B$ may be empty of conditions.

Here are the overlap details. Let $p_j$ be the hypergeometric probability of overlap $j$ between two independent uniform $k$-sets. For $1\le j<k$ drop $B$ in both events. Outside the union the number of rows missing either set must be at most $2t$, with binomial success probability $2q_k-2^j q_k^2$. Expanding the lower tail and dividing by the individual masses gives a normalized second moment contribution bounded by
$$
 p_j\,2^{j^2}\exp\big(k2^{j-k}+O((\ln k)^2)\big).
$$
Indeed the binomial summands after extracting the zero probability have a sum at most $(Ck)^{2t+1}$. The loss from $p_B^{-2}$ fits in the error. The overlap sum is exponentially small in $k$. For $j\le k/2$ the prefactor is bounded by $(k^2 2^{k/2}/n)^j$. For $j>k/2$ it is bounded by $I^{-1}(kn2^{-3k/2})^{k-j}$ with $I=\binom nk2^{-k^2}=\exp(k+o(k))$, while $k2^{j-k}\le k/2$. The diagonal is the reciprocal mean.

For disjoint $P,P'$ the starting events use disjoint columns. Given those events, $F,F'$ are independent uniform $t$-subsets of the respective complements. Except with probability $O((kt+t^2)/n)$, these sets are disjoint from each other and the opposite cores. In this case the two extra events use disjoint fresh columns and have joint probability $p_B^2$. Even the full cost $p_B^{-2}$ on the exceptional event is harmless. This proves concentration.

We will complete **one specified candidate** under the stated conditioning. If its chance of completion is bounded below, so is the chance that some candidate completes. Indeed the expected number of completed candidates is at least a constant fraction of the mean, and its second moment is bounded by the second moment just estimated. Apply Cauchy–Schwarz. All partitions have boundedly many classes for fixed demands. If choices leave several possible finite targets, pass to one fixed target along a subsequence by a finite union bound.

### Completing exterior rows

In Sections 5–6 the active classes are a partition of $P$, a partition of $F$ and possibly a fixed list $W$ of additional $Y$ vertices outside $P\cup F$. For a specified choice, all other rows are independent towards these classes, conditional only on hitting $P$. Tests on the active rows leave these bits fresh. Suppose every $P$ piece has size at least $k^\delta$ for some fixed $\delta>0$, and $|F|+|W|=O(\log k)$. Classify remaining rows by their exact hits on the active classes. Every signature hitting at least one $P$ piece has mean at least
$$
 c_0 n\,2^{-k+k^\delta-O(\log k)},
$$
because a hit on a nonempty piece costs at worst a factor $1/2$, and there are boundedly many pieces. All these classes exceed $k^3$ times any fixed demand with high probability by binomial concentration. The possible hit masks are precisely 3 and, if $X$ is present, 1. They are required by the sieve. Split each class into $b$ parts if needed. No column of a final class has been used, so every row hits every final class with probability $1-o(1)$. Together with fixed active-to-active hits this is a partition giving equality of successor images, as required for a bounded morphism.

## 5. Finite $F$ and a prescribed list of extra vertices

This section treats the 229 mixed cases, the seven cases with $H=0$ and all $Y$ hitting $P$, and the 48 cases with $H=2$ and some $Y$ hitting $P$. Take a fixed list of $b$ vertices for each required $O_0,Y_0,Y_2$ as $F$, so $t\ge1$. Take a fixed number of additional slots for each required $Y_1,Y_3$, at least $b$ each, forming $W$ of size $w$. We may enlarge $W$ when it is nonempty. The corresponding vertices will be chosen among the $N=n-k-t$ rows hitting $P$. The mark count $r$ below is the number of $Y_1$ slots.

Prescribe the square on $F$ so every $Y_2$ row hits a member of $Y$ by its own loop and every other row misses all of $F$. Require no edges from $F$ to $W$. Require rows of $W$ to miss $F$ and, within $W$, prescribe only the loops of $Y_3$. These are fixed finite costs. To realize $Y_1$ every such row must miss $Z$ and hit $X$. It will suffice to hit every $X$ piece. A $Y_3$ row can hit all of $P$. Here and below a hit on every piece means at least one arrow into each piece.

For a specified ordered tuple of distinct vertices of $W$, split $P$ by the entire bit vector towards $F\cup W$. A row has hit 2 precisely if that vector hits $Y$. Split each nonempty pattern into the required $X,Z$ membership labels compatible with its hit, and into sufficiently many pieces for the demands. Details of the choices follow. In all cases require the retained pieces to have sizes bounded below by a fixed positive fraction of $k$. In particular after this split the finite active classes have fixed successor classes, with the arrows from $W$ to these pieces specified as above.

### Mixed hits on $P$ and the all-hit case

First condition on the bits from $P$ towards $F$, which are shared by different choices of $W$. Require all their pattern counts to be within a small fixed relative error of the fair means, an event of probability tending to one. In the mixed case with $w=0$ both types of hit are present with linear counts because $Y$ is nonempty. Split each pattern evenly into the required compatible membership labels, then into $b$ pieces per label. This suffices by the exterior completion argument.

For $w>0$ use one of the following rules for the bits from $P$ into a specified tuple.

* For mixed hits on $P$, retain the ordinary fair distribution.
* If all of $P$ must hit $Y$, enlarge $w$ to at least four and require each vertex of $P$ to hit $W$. This costs $(1-2^{-w})^k$. Conditional on those hits use the uniform distribution on nonzero $w$-bit vectors.

Within **each** fixed pattern towards $F$ take counts of the allowed $W$ vectors within $O(1)$ of their conditional means, rounding deterministically. This costs at most a polynomial factor by the multinomial formula and Stirling. In the mixed case both hit categories occur with positive fixed proportions. Divide each retained joint pattern among the required compatible $X,Z$ labels, then into $b$ pieces per label. In the mixed case divide evenly. In the all-hit case if both labels occur, give $Z$ about one quarter of each pattern. Thus $z=|Z|$ is fixed given the conditioned counts, with $z\le (1-\epsilon)k$ for some fixed $\epsilon>0$ whenever $r>0$ because $Y_1$ requires $X$ to be present. In the all-hit case with $r>0$ we have $z\le k/3$ for large $k$.

Write $\theta=1$ in the mixed case and $\theta=1-2^{-w}$ otherwise. The probability for a specified tuple to satisfy the pattern counts and prescribed active edges is at least
$$
 k^{-C}\theta^k 2^{-rz}.
$$
The $Y_1$ rows pay for missing $Z$, and all remaining required hits on linear pieces have probability tending to one. In these calculations each tuple row was already conditioned on hitting $P$, a normalization by $(1-2^{-k})^{-1}$ per row.

Given the fixed $P$-to-$F$ bits and square of $F$, disjoint tuple tests use independent bits. For tuples sharing $l\ge1$ vertices expose their proposed vectors first. Both proposed $Z$ sets are then determined. Every distinct row playing a $Y_1$ role must miss at least $z$ vertices in $P$. A joint probability bound is $C'2^{-2rz+\min(l,r)z}$. The fraction of such pairs is $O(N^{-l})$, so the normalized contribution is bounded by
$$
 k^{O(1)} N^{-l}\theta^{-2k}2^{\min(l,r)z}=o(1).
$$
For mixed hits use the fixed gap $\epsilon$ when $r>0$. For all hits use $\theta\ge15/16$ and $z\le k/3$ when $r>0$. For $r=0$ there is no saving from a shared mark. This proves concentration of the tuple count under the stated conditioning. For each specified successful tuple the fresh-column completion of Section 4 works with high probability, so the completed count gives a positive conditional chance of success. This argument precedes the averaging over cores.

### All of $P$ misses $Y$ and $Y$ is outside $F$

Here $F$ consists entirely of $O_0$ points, and $W=Y$. Require $P$ to miss all of $W$, costing $2^{-kw}$ per tuple. Require the square on $F$ and its pattern counts from $P$ as before. To keep this cost affordable when $Y_1$ is present, determine the $X,Z$ split **after** seeing the rows of $W$ towards $P$.

In each pattern towards $F$, a positive fraction of $P$ is missed by all $Y_1$ rows and a positive fraction is hit by each individual $Y_1$ row, with probability tending to one. This follows from independent fair bits, since conditioning finitely many rows to hit $P$ changes a high-probability event by $o(1)$. If both labels are required, give $Z$ a small fixed fraction of each pattern from the common misses and give the rest to $X$. If $X$ is absent then $r=0$. Use the single required label when there is only one. Divide each label into $b$ linear pieces. When $r>0$, on the remaining $X$ portion each $Y_1$ row still hits a positive fraction. A uniform balanced partition therefore hits all requirements with high probability, so one can choose a partition deterministically from those satisfying them. The $Y_3$ rows are independent of this selection and hit every required piece with high probability.

The tuple probability is thus at least $c_1 2^{-kw}$ for some $c_1>0$. Disjoint tuples are independent as before, and the normalized contribution at overlap $l\ge1$ is $O(N^{-l}2^{kl})=O(k^{-l})$. The same completion and averaging argument proves the assertion.

## 6. Two growing second layers

In both cases $H=2$ and the entire set $Y$ lies in $F$. There are no extra vertices $W$.

### Some $Y$ points hit $Y$

In $F$ reserve $b$ singletons of each required type $Y_0,O_0$, a total of $v$ points. Let the rest be $Y_2$, of size $s_2=\lceil C\log_2 k\rceil$. Use the vertex order for this initial partition. Require every reserved point to miss all of $F$, with probability $2^{-vt}$, where $t=v+s_2$. This additional event satisfies the counting lemma, since $\ln\mu_t=t\ln k-O(t\ln t+\ln k)$.

Split $Y_2$ by the exact bits towards the reserved points, then evenly into $b$ pieces per pattern. Each piece has size at least $s_2/(2^{v+1}b)$ with high probability. Split $P$ by its bits towards the reserved points, giving all required labels within each pattern and at least $b$ pieces per label. The latter pieces have linear size. Take $C$ large enough that the lower bound on each $Y_2$ size exceeds $3\log_2 k$. All rows of $P$ and of $Y_2$ then hit every $Y_2$ piece with high probability by fresh bits. There are no hits on $P$ from $P\cup F$. Thus all required active classes and edges are determined, and Section 4 completes the image.

### Only $Y_0$ and $O_0$ in $F$

Here $P$ and $Y$ are both independent, all of $P$ hits $Y$, and all of $F$ misses $Y$. In contrast to the excluded two-layer case, the outside layer $F$ can be larger than $Y$. The following scale uses that difference.

Let $j\to\infty$, $k=j2^j$, $r=\lfloor\sqrt2\,j\rfloor$, $t=j+r$, still with $n=k2^k$. Require exactly $j$ columns of the square on $F$ to be empty. These columns identify $Y$, the others $O_0$. Require every $P$ row to hit $Y$. The extra probability in Section 4 is exactly
$$
 p_B=\binom tj 2^{-tj}(1-2^{-t})^r(1-2^{-j})^k .
$$
Column independence on $F$ and the separate rows of $P$ give this formula. In particular $\ln p_B=-O((\ln k)^2)$. By Stirling
$$
 \mu_t p_B \sim
 \frac{j^t e^{-j}}{\sqrt{2\pi k}\ j!\ r!},\qquad
 \frac{\ln(\mu_t p_B)}j\longrightarrow
 \sqrt2(1-\ln\sqrt2)-\tfrac12\ln 2>0 .
$$
Thus the number of successful cores concentrates. Requiring exactly the empty columns, rather than selecting an arbitrary subset of them, makes the count per core unambiguous.

Given their identities, split $Y$ and $O_0$ each as evenly as possible into $b$ pieces. Every $F$ row hits every $O_0$ piece with high probability. Indeed the nonempty-column conditioning on those $r$ columns has probability $1-o(1)$, and without it the error is at most $tb\,2^{-\lfloor r/b\rfloor}$. Rows of $P$ are independent towards $F$ conditioned on hitting $Y$. Classify them by the pieces hit. A possible signature missing $u$ pieces of $Y$ and $v$ of $O_0$ has $u<b$ and mean
$$
 k\,2^{-j(u+\sqrt2 v)/b+O(1)} .
$$
The coefficient $(u+\sqrt2 v)/b$ cannot be one, by irrationality if $v>0$ and by $u<b$ otherwise. Therefore with high conditional probability each possible signature is absent or has at least $k^\delta$ points for a fixed $\delta>0$. At least the all-hit signature survives. Give each surviving signature all the required $P$ labels in balanced pieces, at least $b$ per label, decreasing $\delta$ if needed. This is allowed because every such label has the same hit 2. The exterior completion of Section 4 applies again.

## 7. The rest of the sieve

Outside the covered domain we also transfer the earlier multinomial exclusions and apply a short additional exclusion. Suppose that $X,Y$ are both nonempty, $O$ has no hit 1 or 2, all $P$ points have hit 0, and some point of $Y$ misses $P$. The two-mark estimate in Section 3 leaves at most one $Y$ point. If it is a singleton $y$, choose $x\in X$. In $C=P\cup\{y\}$ the whole square except possibly the loop of $y$ is empty. Outside rows may meet $C$ neither exactly at $x$ nor exactly at $y$. The first moment at $h=|C|$ is at most
$$
 2h^2\binom nh 2^{-h^2}(1-2\cdot2^{-h})^{n-h}.
$$
The term tends to zero at fixed $h$ and is bounded by $C h^2 2^{-h}$ by the Poisson mass bound. Interchanging the tests gives the other orientation.

The audit first runs the general sieve, then applies the new covered cases. Among the remaining cases it excludes 13 labelled tables by [the earlier bounds](TWO_TEST_COMPLETION.md#3-counting-rows-that-miss-the-first-set) and 46 by the preceding argument. This leaves [514 cases up to interchange](../experiments/results/two_test_residual.txt), or 981 with ordered columns. Every remaining case has both $P$-only and $Q$-only points. The outside hit list is 3 or 03. Some such supports are already understood at *unit* demand. The outstanding question concerns arbitrary fixed demands.

The general two-test problem is equivalent to the following demand question on those remaining tables. For every list of fixed demands with realization probability of positive limsup, must there be a positive image realizing them? Sufficiency was proved in Section 2. For necessity use extra letters to distinguish the demanded copies on each row and express exact support and those lower bounds by a finite formula. Negate the requirement and apply the finite model property for the two-test fragment. A nonempty finite frame validating $A$ has positive image limsup by [the finite-image criterion](ALMOST_SURE_FMP.md). This reduction does not resolve the general two-test question.

## 8. Decision procedure and checks

Run `python experiments/verify_colour_capacity.py --replay` with the pinned Lean toolchain and Python 3.11+. The [runner](../experiments/verify_colour_capacity.py) checks 445 Lean theorem declarations across 37 modules and runs the preceding audits followed by the full two-column enumeration. Output from the earlier audits describes their intermediate counts. The [new audit](../experiments/colour_capacity.py) checks interchange of the two columns, the exceptional demands, 25 exact means by enumerating all directed frames through four vertices, and agreement on the 2,385 overlapping cases from the one-letter classification at unit demand.

For formula queries use two operands, with any number of atom names given as nonempty strings. The operators are `and`, `or`, `not`, `dia` and `U`. The default guard `include` requires the first set to be included in the second. Use `either` for comparability in either direction or `covered` for the full region of Section 1. For example, this checks the implication from the first hit to the second under inclusion.

```sh
python experiments/colour_capacity.py --query '{"tests":["p","q"],"formula":["or",["not",["dia","p"]],["dia","q"]]}'
```

For each assignment of truth bits to the universal subformulas, evaluate locally on each letter vector and hit mask. Local diamonds read the two hit bits. Require the membership bits to agree with evaluation of the operands. Discard any choice falsifying the argument of a universal subformula guessed true. On each free row all surviving letter vectors can coexist. For a singleton row try the surviving vectors one at a time. Require at least one vector on each row, a falsifying vector for each universal subformula guessed false, and a falsification of the requested formula. These checks are sufficient by structural induction and the coloured support principle. Necessity follows by using an actual countervaluation. The output gives the table and selected letter vectors for a failure, or almost sure validity under the requested guard.

**Why capacities matter.** Require $P\subseteq Q$, no edges within $Q$, every row hitting $Q$ to hit $P$, and $Q\setminus P$ nonempty. The negation can fail with positive limsup, by the singleton construction on `03/-/0/0`. If instead $Q\setminus P$ must contain both a point satisfying a fresh letter and one falsifying it, the negation is almost surely valid. Indeed the two-mark exclusion applies if $P$ is nonempty. If $P$ is empty, no row may hit the nonempty $Q$, excluded by two-step universality. The audit tests both formulas.

These checks verify deterministic reductions and finite calculations. The asymptotic estimates, in particular the conditional tuple arguments and the logarithmic second layer, require independent mathematical review.
