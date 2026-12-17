# Finite counterframes when the tested union is independent

**Research draft.** The deterministic results indicated below have [Lean proofs](../RandomKripke/TestAssignments.lean). The asymptotics, the type bound and the general construction in Sections 3–6 are hand arguments. [Finite checks](../experiments/test_assignments_audit.py) test the constructions. The unrestricted finite model property remains open in this project.

## 1. Result

Use independent fair bits for all ordered pairs including loops. Let $A$ consist of formulas valid with probability tending to one. Validity quantifies over all valuations and points. The language has Boolean connectives, local diamond and the universal box $U$. Expand local boxes by duality. List all distinct operands of local diamonds of a fixed formula $a$ as $T_1,\ldots,T_d$. The list may include additional tests provided their local operands also appear. Write $P_i$ for the truth set of $T_i$ under the current valuation, and $S=\bigcup_i P_i$.

Consider failures of $a$ **under the condition that $S$ has no internal edges**, including loops. Equivalently study ordinary failures of

$$
g(a)=U\left((\bigvee_i T_i)\to\bigwedge_i\neg\Diamond T_i\right)\to a .
$$

This guard introduces no new test. Empty disjunctions and conjunctions have their usual meanings. Test sets may overlap, and the number of letters, nesting of universal boxes and number of tests are unrestricted.

**Theorem.** There is a finite decision procedure with three outcomes for $g(a)$.

1. The failure probability tends to zero.
2. It tends to one. A fixed finite counterframe is a surjective bounded-morphic image of the random frame with probability tending to one.
3. Its liminf is zero and its limsup is one. A fixed finite counterframe has image probability tending to one along an explicit subsequence.

In both positive cases the fixed frame validates **every formula in $A$**. In particular this gives the finite model property relative to $A$ for the guarded formulas. It also supplies a finite counterframe for $a$ whenever guarded failures have positive limsup. By the [finite-image reduction](ALMOST_SURE_FMP.md) the same witnesses work for the translation replacing $U$ by two local boxes. The restriction concerns the designated test list before translation.

### Finite decision rule

At a point $x$ record the two masks

$$
M_x=\{i:x\in P_i\},\qquad H_x=\bigcup_{xRy} M_y .
$$

Call $x$ outside if $M_x=\varnothing$. Write $m(W)=\bigcup_{x\in W}M_x$. A subset $W\subseteq S$ is **omitted** if there is no outside point $y$ with $H_y=m(W)$. Count actual subsets. Two subsets with the same missing mask count twice.

Search finite countervaluations with independent $S$, keeping the following two kinds.

* **Complete.** No subset is omitted.
* **One omission.** A unique subset $W$ is omitted, and $\varnothing\ne W\subsetneq S$.

If $v$ letters occur in the formula and list, at most $2^{v+2d}$ points suffice for this search. A complete example gives outcome 2. Otherwise an example of the second kind gives outcome 3. If neither exists the result is 1. The bound concerns the **search input** to the image construction. The counterframe validating $A$ may be larger.

## 2. Exact simultaneous copying on profile frames

This part works without independence. For a finite frame $D$ keep its points and add a point for every pair $(I,O)$ of subsets of the old points. The pair specifies incoming and outgoing old neighbours, respectively. The new part is complete including loops. This is the [profile frame](../RandomKripke/ProfileFrame.lean), a fixed image with probability tending to one.

A labelling by old points fixes all old points. We require every point to hit the pulled-back $P_i$ exactly when its label hits $P_i$ in $D$. Put $K=\bigcap_x H_x$. Such a labelling exists **iff** a mask $L$ satisfies both conditions below.

1. For each old subset $O$ some $y$ has $M_y\subseteq L\cap K$ and $H_y=L\cup m(O)$.
2. The union of $M_y$ over $y$ with $M_y\subseteq L\subseteq H_y$ equals $L$.

Indeed, take $L$ to be the union of memberships of labels used on the new part. For condition 1 examine a point with all incoming old bits present. Condition 2 holds because every new point sees all new points. Conversely reserve a point for each label eligible in condition 2. Give it empty incoming set and outgoing set

$$
\{y\}\cup\{z:yRz,\ M_z\not\subseteq L\}.
$$

These points are distinct since $y$ is the only member with mask contained in $L$. Fill every remaining position by condition 1. This preserves old hit sets and realizes $L$ exactly. Lean proves `simultaneous_iff` and `compatible_counterframe`.

More generally, a surjective labelling of any new frame by points of the example suffices if it preserves the hits on these particular sets. Pull back the letter valuation. Structural induction uses surjectivity at $U$ and the appropriate hit test at each diamond. See `relabel_tests` and `relabel_counterframe`. This labelling serves a different purpose from the bounded morphism from a random frame onto the new frame.

Under independence every member of $S$ has empty hit mask. Condition 2 forces $L=\varnothing$. Condition 1 now says precisely that no subset is omitted (`independent_assignment` and `omitted_iff`). This proves outcome 2 whenever a complete example exists.

## 3. Why the two kinds suffice

The estimates below hold simultaneously for all valuations, even ones selected after inspecting the frame.

* If $S$ is empty on a nonempty frame there is no omission. If $S$ is nonempty and the empty set is omitted, every outside point hits $S$. Together with independence this makes $S$ a kernel (`omitted_empty_kernel`), absent with high probability by [the length-one estimate](../RandomKripke/MissedCycleLimit.lean).
* If there are two distinct omissions, there are two of size at most $d+1$. In each set retain at most one representative per bit, also keeping one point of the set difference on the appropriate side. See `two_small_omissions`. An omitted $W$ forbids an outside row having **exactly** $W$ as its neighbourhood in $S$.

Thus the probability of two omissions is at most

$$
\sum_{k=1}^n C_d k^{2d+2}\binom nk 2^{-k^2}(1-2q)^{n-k},
\qquad q=2^{-k}.
$$

Choose $S$ and the two small forbidden neighbourhoods. No enumeration of colourings is needed. With $\lambda=nq$, the term without the polynomial is at most
$e^{2kq}\lambda^k e^{-2\lambda}/k!\le e^2 2^{-k}$
by the Poisson mass bound. Each fixed term tends to zero. Dominated convergence proves the assertion.

In a unique omission each point has a private bit within $W$, since deleting a point without one preserves the union (`omitted_private`). Thus $|W|\le d$. The case $W=S$ has vanishing probability. For each fixed $1\le k\le d$, the probability that some $k$-set has no outside row hitting all of it is at most $\binom nk(1-2^{-k})^{n-k}$.

### Compression

Keep one representative per realized triple of letter vector, $M$ and $H$. Draw an edge between representatives whenever some pair in their classes had an edge. Independence persists. By induction, each subformula has its original value throughout its class, and that value persists at the representative. In the diamond step the operand is listed, and the existential quotient preserves the union of successor masks since the whole source class has the same $H$. The global step uses that all classes survive. Apply this also to the tests themselves.

The set of outside hit masks is unchanged. Every omitted subset of representatives would have been omitted in the original. A unique omitted $W$ survives intact since no other point of $S$ can duplicate the mask of a member of $W$. Deleting that member or adding its duplicate would give another omission. At least one unmarked point survives when $W$ was proper. This proves the search bound. We have proved outcome 1 in the absence of both kinds.

## 4. Counting the unique omission

Fix an example of the second kind. Let $r=|W|\ge1$ be fixed. In a random frame choose a $k$-set $C$ and a marked $r$-subset $D\subset C$. Require $C$ independent and forbid every row outside $C$ from meeting $C$ exactly in $D$. Retain the notation $q=2^{-k}$ and $\lambda=nq$. The expected count is

$$
\mu=\binom kr I(1-q)^{n-k},\qquad I=\binom nk2^{-k^2}.
$$

This extends the single-mark construction in [Small Central, Proposition 2](SMALL_CENTRAL.tex). The forbidden row points **towards** the marks. The [MODAL-KERNEL calculation](MARKED_KERNEL_IMAGES.md) has a different orientation.

**Low subsequence.** Put $n=3s2^{s-1}$. With $a_k=\lambda/k$, Stirling gives
$\mu\le C k^{r-1/2}\exp[-k(a_k-1-\ln a_k)]$.
For $k\le s$ we have $a_k\ge3/2$ and for $k>s$ we have $a_k\le3/4$. This gives a summable bound, and each fixed term tends to zero. Sum over $k$ and $1\le r\le d$. By Section 3, if no complete example exists then the guarded failure probability tends to zero on this subsequence.

**High subsequence.** Set
$$
n=\left\lfloor2^k(k+\tfrac12\sqrt{k\ln k})\right\rfloor .
$$
Here $\ln I=k+o(k)$ and
$\mu\sim k^{r-5/8}/(r!\sqrt{2\pi})\to\infty$.
Indeed $I\sim\lambda^k/k!$, $(1-q)^{n-k}\sim e^{-\lambda}$ and $k(a_k-1-\ln a_k)=\tfrac18\ln k+o(1)$.

The count divided by $\mu$ tends in probability to one. To check this let $p_j$ be the hypergeometric probability that two independent uniform $k$-sets overlap in $j$ points. Disjoint events here depend on disjoint columns. For $1\le j<k$ the shared inner constraints save $j^2$ bits. Drop the outside tests inside the union. Beyond it, joint violation in one row has probability at most $q^2 2^j$ since both neighbourhoods are prescribed. The normalized contribution to the second moment is at most

$$
p_j2^{j^2}\exp(\lambda 2^{j-k}+o(1)),
$$

uniformly, by $kq+nq^2=o(1)$. For $j\le k/2$ the prefactor is at most $(k^2 2^{k/2}/n)^j$ by a union bound over $j$ common points. For $j>k/2$ put $b=k-j$. The prefactor is

$$
I^{-1}\binom kb\binom{n-k}b2^{-2kb+b^2}
\le I^{-1}(kn2^{-3k/2})^b.
$$

The exponential factor is at most $\exp(\lambda/2+o(1))$ here. Both sums vanish. On the same set with distinct marks the two forbidden patterns are mutually exclusive, so the contribution is at most $I^{-1}$ using $1-2q\le(1-q)^2$. Identical pairs contribute $1/\mu$. This proves concentration.

## 5. Building a fixed image from the marked set

There are two requirements. Every old point must occur as a label, even if several labels agree on the tests. Also, for the random frame to map onto a fixed finite frame, each class must have a fixed set of successor classes. Here is a construction meeting both.

Condition on one specified successful candidate. Identify $D$ with $W$ by a deterministic bijection. Split $C\setminus D$ as evenly as possible into one class per point of $S\setminus W$, using the vertex order to break ties. Each marked point forms a singleton class. The unmarked classes together form one block.

For every $B\subsetneq W$ let $T_B$ consist of outside rows meeting $C$ precisely in the marked points of $B$. Conditional on the candidate its size is binomial with parameters $n-k$ and $q/(1-q)$. There are only $2^r-1$ such sets. Each has mean $\lambda+o(1)$ and variance $O(k)$. Write $s_k=\sqrt{k\ln k}$. By Chebyshev and a finite union bound, with conditional probability tending to one, simultaneously

$$
k+\tfrac14 s_k\le |T_B|\le k+\tfrac34 s_k .
$$

Each $T_B$ forms another block. Split it as evenly as possible into one class per outside label $y$ of the example with $H_y=m(B)$. Such labels exist by uniqueness of the omission. A label may be reused. Call the classes within blocks **pieces**. Give each piece weight $1/l$ if its block has $l$ pieces. Marks are separate from the pieces.

### The remaining rows

Condition further on the identities of the $T_B$ satisfying the bounds. Every remaining row hits the unmarked block. Its signature records the subset of marks hit and exactly which pieces it misses. These rows are independent for purposes of the signatures. Their bits towards $C$ are fair conditional on hitting at least one unmarked point, and bits towards the $T_B$ are still fresh. This conditioning leaves all columns of remaining vertices unexposed.

Use exactly the signatures whose total missed weight $w$ is **strictly less than one**. To justify this threshold, for a miss list $J$ excluding the possibility of missing the entire unmarked block, the signature probability is

$$
\frac{2^{-r}}{1-2^{-(k-r)}}
\prod_{Q\in J}2^{-|Q|}
\prod_{Q\notin J}(1-2^{-|Q|}),
$$

where products range over pieces. Each piece has size its weight times $k+o(k)$, with a bounded rounding error. Thus for $w<1$ the mean count is $2^{(1-w)k+o(k)}$, and for $w>1$ it tends to zero. If $w=1$ and the signature is possible, some missed piece comes from a $T_B$. Its block has excess at least $s_k/4$ over $k$, while the unmarked block has deficit only $r$. Consequently the number of missed vertices is at least $k+c s_k-O(1)$ for a fixed $c>0$. The expected count is $O(k2^{-c s_k})=o(1)$. This handles equalities even when several block weights add to one.

There are finitely many signatures independent of $k$. By binomial concentration and Markov's inequality, with conditional probability tending to one each retained signature has more than $k^3$ times the number of labels in the example, and there are no others. For a retained signature let $N$ be the subset of $S$ represented by the marks and unmarked pieces hit. It includes an unmarked point, so $N\ne W$. Split this signature evenly into classes, one per outside label $y$ with $H_y=m(N)$. Such a label exists. These are the **exterior classes**.

Every outside label occurs. Take its actual neighbourhood in $S$ in the original example. If confined to marks, that neighbourhood is a proper subset of $W$ and the label occurs in the corresponding $T_B$. Otherwise the signature hitting those active classes and all $T_B$ pieces has missed weight below one and supplies the label.

### Edges of the target

| Source | Towards marks and unmarked pieces | Towards $T_B$ pieces | Towards exterior classes |
|---|---|---|---|
| Mark or unmarked piece | none | all | all |
| Piece of $T_B$ | exactly the marks in $B$ | all | all |
| Exterior class | as in its signature | as in its signature | all |

The first two rows of the middle column hold with high conditional probability. There are $O(k)$ source vertices, and each such destination piece has linear size with fresh bits in these rows. For the last column, the final splits use only previously exposed information. The probability that any vertex misses a required exterior class is at most $O(n2^{-k^3})$. All other entries are already enforced. Edges here mean that **each** source vertex has a successor in the indicated class, and absent edges require none. The partition therefore gives a surjective bounded morphism.

The table and its labels are fixed independently of $k$. Its hit masks are exactly those of the labels. By Section 2 the resulting finite frame refutes the guarded formula. The conditional estimates concerned a specified candidate. The expected number of successful candidates failing completion is $o(\mu)$, hence by Markov's inequality and Section 4 some candidate completes with probability tending to one along the high subsequence. This avoids conditioning on a randomly selected witness. Validity passes to bounded-morphic images, so the frame validates $A$. This proves the theorem.

## 6. A sharp change at two local tests

Put $E=\neg\Diamond p\land\neg\Diamond q$. Consider

$$
\neg\big[p\land\neg q\land\neg U\neg q\land
 U(p\to E)\land U(q\to E)\land U(\Diamond p\to\Diamond q)\big].
$$

The two operands are just $p,q$. Failure is equivalent to a nonempty $q$-set and a point $x$ outside it, together independent, such that every row reaching $x$ reaches the $q$-set. Retain only $x$ from $p$ for one direction and take $p=\{x\}$ for the other. See `two_test_syntax` and `two_test_iff`. In any failure the subset $\{x\}$ is omitted, since hitting only $p$ is prohibited. There is no complete example.

For a one-omission example use singletons $p=\{x\}$ and $q=\{z\}$ and three outside labels with neighbourhoods $\varnothing,\{z\},\{x,z\}$ in the union. The table of Section 5 has five points in this case, precisely the target in [Small Central, Proposition 2](SMALL_CENTRAL.tex). Thus the failure probability oscillates between liminf zero and limsup one. By the [one-test theorem](ALMOST_SURE_FMP.md) a single distinct operand always gives a zero-one law in the language with $U$. Two suffice for oscillation. This counts operands after expanding local boxes, with $U$ primitive.

## Verification and scope

Run `python experiments/verify_test_assignments.py --replay` from the repository root with Python 3.11+ and Lean 4.36.0. The [runner](../experiments/verify_test_assignments.py) pins nine statements and checks 431 theorem declarations including dependencies across 35 modules. The finite audit checks simultaneous assignments independently on 2,081 tables, builds 5,597 one-omission images plus three regression examples, evaluates 438 overlap cases, and checks the first moment by enumerating every directed frame with loops allowed through order four. It also reproduces the [one-letter reduction](TWO_TEST_TABLES.md). No finite check establishes an asymptotic estimate.
