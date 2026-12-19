# Minimum counterframe orders from a three-test support

**Status.** This is a hand proof for independent review. It uses the hand construction in [Reserve Support](RESERVE_SUPPORT.md#exactly-one-exterior-row-missing-the-reserve), the [Lean mark cap](../RandomKripke/ReserveSupport.lean) and the [finite-image criterion](../RandomKripke/AlmostSureFMP.lean). The minimum-order result and the asymptotic probability estimates below have not been formalized. [Finite checks](../experiments/reserve_order.py) test the counting identity and particular formulas. No general finite model property is assumed.

## Statement

On labelled frames with independent fair directed edges including loops, fix three disjoint tests $A,B,C$. A row records membership and which tests are reached in one step. Fix $u\in\{0,1\}$. Require exactly these rows, each occurring at least once.

| Membership | Hits |
|---|---|
| $A$ | $C$ |
| $B$ | $C$ |
| $C$ | $C$ |
| none | $AC$ |
| none | $ABC$ |
| none | $A$ if $u=0$, or $AB$ if $u=1$ |

Call the last row exceptional, and let $W$ be its set of sources. Require at least $r\ge1$ points in $W$. Put $L=2^r$. The proposed **minimum order of a positive image** supporting these demands is
$$
                 N(r)=r+1+L\,2^{2L}.
$$
Here a positive image is a fixed finite frame such that the probability of a surjective bounded morphism onto it has positive upper limit. In particular $N(1)=34$, $N(2)=1027$ and $N(3)=524292$.

The upper bound uses a subsequence. The lower bound must hold on every sequence. We show that with probability tending to one **every** quotient supporting the demands has at least this order. An arbitrary finite frame supporting the table need not have that many vertices.

## Upper bound

Use the [specified blank count construction](RESERVE_SUPPORT.md#a-specified-blank-count) with $d=b=1$, exceptional bit $u$ and exactly $r$ exceptional points. The target has $2L$ pieces, one mark and $r$ exceptional vertices. The number of allowed lists of missed pieces is
$$
 \sum_{i=0}^{L-1}\binom{2L}i+\binom{2L-1}L-1=2^{2L-1}-1.
$$
At size $L$ the distinguished reserve piece must be seen, and the list consisting of the entire core is excluded. Each list contributes $2L$ vertices for the mark bit and the word on the exceptional vertices. The total is $N(r)$. We may also prescribe **any** relation on the $r$ exceptional points. Replace the all-ones square on $W$ by that relation in both the target and the conditioning event. The probability factor remains $2^{-r^2}$, since these columns on these sources were still fresh. No other part of the construction uses that square.

## Localization for the lower bound

Suppose a sample maps onto a target supporting the table. Pull the three tests back to the sample. For any set of target points, hitting its preimage is equivalent to hitting that set at the image point. This follows from equality of the successor images. In particular every row is preserved.

With high probability the [mark cap](../RandomKripke/ReserveSupport.lean) holds simultaneously for all such pullbacks, so $B=\{x\}$. Write $S=A\cup B$ and $k=|S|$. This is a successful placement in the sense of [Craig Depth](CRAIG_DEPTH.md#a-missing-member-recurs). The exterior points blank on $S$ must be exactly $E=C$, since every point of empty membership sees $A$. The other exterior points form $V$. The exceptional set $W$ consists precisely of those members of $V$ missing $E$, all of them with the same bit $u$ on $x$.

We need three uniform controls. Below $\log_2$ is binary and $\ln$ is natural. We count **all** specified placements satisfying just the necessary conditions so far. In particular we do not condition on picking a successful placement from a sample. We have not imposed the requirement that $S\cup E$ see $E$.

1. **Size of the independent set.** Let $p=2^{-k}$ and $\lambda=np$. The expected number of successful placements of size $k$ is
   $$
     \mu_k=k\binom nk p^k(1-p)^{n-k}
           \le D\sqrt{k}\exp[-kH(\lambda/k)],\qquad H(y)=y-1-\ln y .
   $$
   Use $\binom nk\le n^k/k!$, Stirling and $(1-p)^{n-k}\le e^{-\lambda+kp}$, with $kp$ bounded. Outside $1/2\le\lambda/k\le2$ this bound is summable in $k$ uniformly in $n$ and tends to zero at each fixed $k$. Thus the probability of any success outside the range tends to zero. There are at most three sizes inside it since $\lambda/k$ decreases by a factor of at least two per step. They satisfy $k\to\infty$ and $k=\log_2 n-\log_2 k+O(1)$.

2. **Size of the reserve.** Given a specified success, $t=|E|$ has law $\operatorname{Bin}(n-k,1/(2^k-1))$. In the retained range its variance is comparable to $k$. Its maximum point mass is $O(k^{-1/2})$, by applying Stirling at the binomial mode, which is within one of the mean. Thus the expected number of successful placements at each given $(k,t)$ is bounded by an absolute constant. Given the identity of $E$, put $v=n-k-t$ and $p_t=2^{-t}$. The chance of nonempty $W$ with no forbidden bit is
   $$
      (1-p_t/2)^v-(1-p_t)^v\le\min(vp_t/2,e^{-vp_t/2}).
   $$
   This follows from the independent uniform mark bits in $V$ and the still fresh columns of $E$. For $t>\log_2 n+K$, summing the first bound costs $O(2^{-K})$. For $t<\log_2 n-K$, $v\ge n/2$ for large $n$, and the second gives a tail bounded by $\sum_{i\ge K-1} e^{-2^i/4}$ for integer $K\ge1$. After multiplication by the constant placement bound and summation over the retained $k$, both errors can be made arbitrarily small.

3. **Number of exceptional points.** Fix $K$. At the remaining finitely many sizes $t$ per $k$, $|W|$ has conditional mean $v2^{-t}\le 2^K$ before restricting the mark bits. By Markov and the same placement bound the probability of some remaining placement with $|W|>R$ is $O_K(1/R)$.

Thus for any desired error take fixed $K$, then fixed $R\ge r$ sufficiently large. It suffices to prove a uniform conditional error $o(1)$ in the retained ranges, where $|t-\log_2 n|\le K$ and $r\le |W|\le R$. The total expected number of placements at these $(k,t)$ is $O_K(1)$.

## Distinct points forced in every quotient

Fix one placement and condition on success, the identities of $E,W$ and the required $W$ mark bits. The arguments below concern all partitions of $W$ into $r$ nonempty labelled blocks. There are at most $r^R$ assignments. This permits a quotient and a grouping of its exceptional vertices to depend arbitrarily on the sampled edges.

For a specified partition, split each of $A,E$ into $L$ pieces by its vector of hits on the $r$ blocks. Each bit is zero exactly when the source misses the entire block. Columns in $W$ have not been exposed. Each word has probability at least $2^{-R}$, since one specified assignment of edges on $W$ realizes it. By binomial concentration, with probability $1-o(1)$ all $2L$ pieces have size at least $c_R k$ for some $c_R>0$. Condition on these pieces by exposing just the $A,E$ sources on the columns of $W$.

Consider the rows of $V\setminus W$. On $A$ and $E$ their words are independent, uniform nonzero words on each set. Their mark bits and words on $W$ are independent of these and fair. Different rows remain independent. For a list $J$ of pieces to miss, require a hit on every piece outside $J$. The list must leave at least one piece of each kind. Write $M(J)$ for the total size of the missed pieces. For any prescribed mark bit and **block hit vector**, the probability of that signature is at least
$$
       2^{-R-1-M(J)}\prod_{G\notin J}(1-2^{-|G|}).
$$
Indeed conditioning on a nonzero word on each set can only increase the probability of the allowed pattern. The product tends to one uniformly. We count lists with $n2^{-M(J)}\to\infty$.

* If $J$ contains pieces of at most one kind, its weight is bounded by $\max(k-1,t)-c_Rk$. This gives $2(2^L-1)-1$ lists, counting the empty list once.
* If $J$ contains a nonempty proper subset of each kind, its complement does too. The two weights sum to
  $$
      (k-1)+t=2\log_2 n-\log_2 k+O_K(1).
  $$
  For the lighter member, breaking ties arbitrarily, $n2^{-M(J)}\ge c_K\sqrt k$ for a constant $c_K>0$. This gives $(2^L-2)^2/2$ more lists.

There are altogether $2^{2L-1}-1$ selected lists. Every selected signature has diverging expected count among the $n-O_K(k)-O(R)$ independent rows. The probability of absence is bounded by the exponential of the negative expectation. A union bound over the fixed number of signatures and partitions gives the claimed uniform $o(1)$ error. This proves simultaneous occurrence after removing the conditioning, by the preceding first-moment bounds and then letting the prescribed error go to zero.

Finally, partition the exceptional **target** vertices into $r$ nonempty blocks and pull them back. The pieces are preimages too, because membership and block hits are preserved. Distinct pieces therefore need distinct target points. Distinct signatures in $V\setminus W$ need distinct points because their hits on the pieces, mark or blocks differ. None can coalesce with $W$, which misses $E$, or with the points in $S\cup E$, which have nonempty membership. The lower bound is
$$
     r+1+2L+2L(2^{2L-1}-1)=N(r).
$$
A fixed smaller target would have image probability tending to zero. This completes the proposed minimum-order proof.

## Consequences for formulas

Use the language with the universal modality $U$ and put $Ef=\neg U\neg f$. A row is a conjunction of signs of $A,B,C,\Diamond A,\Diamond B,\Diamond C$. Require the disjunction of the six rows everywhere and each ordinary row somewhere. Let $w_*$ denote the exceptional row formula.

**Three local tests.** Using fresh letters $z_0,\ldots,z_r$, conjoin for every $1\le i\le r$
$$
       U(z_{i-1}\to z_i)\quad\land\quad E(w_*\land z_i\land\neg z_{i-1}).
$$
The nested truth sets ensure distinct witnesses. Conversely $r$ exceptional points suffice by taking successive prefixes. Negate this whole requirement, including the table conditions, to get a formula $F_r$. It has linear syntax-tree size in $r$ counting each letter occurrence as one node. Its only local diamond operands are the three atoms. The minimum order of a finite frame validating the entire almost sure logic and refuting $F_r$ is $N(r)$, doubly exponential in $r$.

**More local tests.** For $m\ge1$ put $r=2^m$. Replace the prefix conditions by $U(w\leftrightarrow w_*)$, $Ew$ and the following conditions everywhere on $w$. Here $w$ is a fresh letter, keeping the local depth at one.

* Require $\Diamond w$ and $c_0$. Use $m$ bits $p_0,\ldots,p_{m-1}$, least significant first. For $0\le i<m-1$ require $c_{i+1}\leftrightarrow(c_i\land p_i)$.
* For each $0\le i<m$ require
  $$
      ((p_i\mathbin{\mathrm{xor}} c_i)\to\Box(w\to p_i))
      \ \land\
      (\neg(p_i\mathbin{\mathrm{xor}} c_i)\to\Box(w\to\neg p_i)).
  $$

A path through $w$ increments the bit string modulo $2^m$ and can be continued at every step. Its first $2^m$ points are distinct. Conversely prescribe a directed cycle of length $2^m$ on the exceptional square in the upper construction. Label it by the successive integers and the carries. This attains the lower bound. The negation of the full requirement now has linear syntax-tree size in $m$ and minimum counterframe order $N(2^m)$, **triply exponential** in $m$. Already $m=2$ gives order $68\,719\,476\,741$. This number comes from the formula for the order, without constructing that frame.

For either family, existence of the positive image refuting the formula puts the formula outside the almost sure logic. For the language with $U$ the correspondence of nonempty finite validating frames and positive images is [`positive_image_iff`](../RandomKripke/AlmostSureFMP.lean). For the basic language replace $U$ with $\Box\Box$ throughout. This gives modal depth three. The positive image has two-step reachability everywhere, inherited from typical samples, so the upper bound persists. For the lower bound the [component argument](ALMOST_SURE_FMP.md#1-a-common-criterion) restricts a basic counterframe validating the almost sure logic to the two-step cone of the failure point. This cone has at most the original order, validates the entire logic with $U$ and refutes the original formula. Thus the same minima hold in both languages. The three-operand assertion concerns the version with $U$.

These are size bounds for specific formulas that have finite counterframes. They leave the general finite model property open.

## Finite checks

Run `python experiments/reserve_order.py`. The script counts the complementary lists independently for $r=1,2,3$. It evaluates both languages, both exceptional bits and the prefix witnesses for $r=1,2$ on the constructed frames, with negative controls. It checks the one-bit counter on a cyclic exceptional pair and on the original square. For two through five bits it tests the carry rules on small auxiliary frames without claiming those frames are positive images. These tests certify neither the asymptotic estimates nor minimality.
