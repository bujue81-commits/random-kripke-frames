# Three nested hit sets and a joint bound on two demands

**Research draft for independent review.** The model has independent fair bits for all ordered pairs, loops included. The probability arguments here are hand proofs. [Lean](../RandomKripke/ThreeLevels.lean) checks the guard, the finite counterframe implication with a transfer hypothesis, and one arithmetic simplification. The [solver](../experiments/three_levels.py) uses integer and rational comparisons.

The [disjoint-variable application](DISJOINT_WINDOWS.md) uses the locations of the successful sizes in Sections 3 and 4 to study Craig interpolation for the almost sure logic itself.

## 1. Scope and result

Use any fixed finite list of tests. A vertex has membership set $M$ and hit set $H$, the union of the memberships of all its successors. An exact support specifies precisely the pairs $(M,H)$ that occur. Each listed row has a fixed positive integer demand, a lower bound on its multiplicity. Write $J$ for the union of all memberships. Assume

* the hit sets are exactly $\varnothing,A,J$ with $\varnothing\subsetneq A\subsetneq J$,
* points hitting nothing carry no bit of $A$,
* points hitting just $A$ have empty membership.

Set $B=J\setminus A$. Abbreviate $\varnothing$ by $0$. Use the following names for classes of points and calligraphic letters for the families of nonempty membership sets in the corresponding classes.

| Class | Membership | Hit | Demand notation |
|---|---|---|---|
| $F$ | $0$ | $0$ | $c$, set to zero if absent |
| $E$ | $0$ | $A$ | $e\ge1$ |
| $O$ | $0$ | $J$ | arbitrary if present |
| $P$ | nonempty subset of $B$ | $0$ | by mask |
| $X$ | nonempty subset of $A$ | $J$ | by mask |
| $Z$ | contains a bit of $B$ | $J$ | sum $q$ |

A **positive** answer means that some fixed finite frame meeting these requirements is a surjective bounded-morphic image of the sample with positive limsup probability. A **zero** answer means the probability of meeting the requirements in the sample tends to zero. These answers are incompatible by pullback. A free support gives a positive answer for every fixed demand vector.

**Classification.** First require $O$ and $\bigcup\mathcal X=A$, returning zero on failure. Then use the first applicable case.

1. If $\bigcup\mathcal Z\supseteq B$, the support is free.
2. If $\mathcal Z$ is empty and $\mathcal P=\{B\}$, the support is free. If $\mathcal Z$ is empty in any other case, require $c=0$, $A\in\mathcal X$, $B\in\mathcal P$ and total demand one on all proper subsets of $B$ in $\mathcal P$. These conditions suffice.
3. From now on $q\ge1$ and some bit of $B$ has no supplier in $\mathcal Z$. Require **every** such bit in **every** mask of $\mathcal P$. Failure gives zero.
4. If $c=0$ and $A\in\mathcal X$, the answer is positive exactly when the following system is feasible. Use nonnegative weights $p_M$ on $\mathcal P$ and $z_N$ on $\mathcal Z_A=\{N\in\mathcal Z:A\subseteq N\}$.
   $$
   \sum p_M=1,\qquad \sum z_N\le 2^{-e},\qquad
   \sum_{M\ni i}p_M+\sum_{N\ni i}z_N\ge1\quad(i\in B).
   \tag{1}
   $$
5. In all remaining cases require $\mathcal P=\{B\}$. Compute the fractional cover cost
   $$
   \tau=\min\left\{\sum_{M\in\mathcal X} w_M:
          w_M\ge0,\quad\sum_{M\ni i} w_M\ge1\ (i\in A)\right\}.
   $$
   Put $u=2^{-c}$ and $D=1-2^{-q}$. The answer is positive if $\tau D\le u$. When $\tau D>u$ the answer is positive exactly when
   $$
   G=(1+\tau)\ln\frac{1+\tau}{D+u}+\tau\ln\frac{u}{\tau}\ \ge 0.
   \tag{2}
   $$

Masks in $\mathcal Z\setminus\mathcal Z_A$ can still have any fixed demands in case 4. In case 5 only $q$ matters among the $Z$ demands. In particular the answer can depend on two demands **together**.

### Example with three tests

Take $A=\{a\}$, $B=\{b,d\}$. Include all six rows, with just one mask in each of $\mathcal P,\mathcal X,\mathcal Z$, respectively $\{b,d\},\{a\},\{b\}$. For $c,q\ge1$ the answer is positive exactly for
$$
                                  c+q\le4.
$$
Thus $(1,3),(2,2),(3,1)$ all work and $(2,3)$ fails. Independent upper bounds on individual rows cannot describe this set. This example has four memberships and three hit sets, outside both restrictions of [the preceding draft](JOINT_HITS.md). The middle pair is critical in (2). The other equality in (2) occurs, for example, with four tests, $A=\{a,b\}$, $B=\{d,f\}$, $\mathcal P=\{B\}$, $\mathcal X=\{\{a\},\{b\}\}$, $\mathcal Z=\{\{d\}\}$ and $(c,q)=(2,1)$.

## 2. Basic reductions and size bounds

With high probability every ordered pair has a path of length two. Start at a silent vertex and end at a supplier of a $B$ bit. The middle vertex has empty membership and hits $J$, giving $O$. A point of $E$ needs suppliers of all of $A$ without any $B$ bit, giving the condition on $\mathcal X$.

For either free case give all demanded copies arrows to every point whose membership is contained in their hit. This realizes all rows. Apply the [profile criterion](INDEPENDENT_TESTS.md#2-exact-simultaneous-copying-on-profile-frames). In case 1 choose new membership union $J$, using $O$ for every required empty label and $X,Z$ for the suppliers. In the free part of case 2 use union $A$ with suppliers $X$. Adding old hits to $A$ yields $A$ or $J$ since the only old mask with any $B$ bit is $B$. Use $E,O$ respectively.

Projection onto the $B$ tests gives simultaneous hits. The [two-mark bound](JOINT_HITS.md#2-the-simultaneous-hit-criterion) proves case 3 even when several rows coalesce. In case 2 with a proper $P$ mask, the independent-square argument there excludes two distinct proper points. Their two singleton words on $P$ would both be forbidden. A unique proper point forces another point with mask $B$ by the membership union.

For the rest put $k=|P|$, $T=P\cup E\cup F$, $s=|T|=k+f$, $L=\log_2 n$, $\lambda=n2^{-k}$. There is a $B$ bit supplied precisely by $P$, so $T$ is exactly the set of vertices missing $P$. All of $T$ misses $Z$. For any choice of $C\subseteq F$ of size $c$ let
$$
 W_0=\{v\notin T:T\text{ misses }v\},\qquad
 W_C=\{v\notin T:P\cup C\text{ misses }v\}.
$$
Here a set misses a point if none of its rows sends an edge to that point. Thus $Z\subseteq W_0$ and $X\cup Z\subseteq W_C$.

Write $\mathrm{BinMass}(n,p;m)$ for a binomial point probability. The expected number of choices of $P,T$ passing the test defining $T$ is
$$
                   \binom{s}{k}\mathrm{BinMass}(n,2^{-k};s).
\tag{3}
$$
Only columns in $P$ have been exposed. For fixed sets the two incoming counts are binomial with means $(n-s)2^{-s}$ and $(n-s)u2^{-k}$. A union bound for $C$ costs at most $s^c$.

If $Z\ne\varnothing$, the [uniform estimates for (3)](JOINT_HITS.md#3-why-the-budget-is-2-f) apply. The independent square gives $k\le L+\sqrt L+1$. Multiply (3) by $n2^{-s}$ for $W_0\ne\varnothing$ to exclude $s>20L$ by the entropy bound on $\binom{s}k$. Binomial tails then give $|k-L|\le4\log_2 L$. Every bit has at least $L-4\log_2 L$ suppliers, since any smaller set has mean at least $L^4$ missed rows, and the lower tail at $20L$ beats $\exp(O(L^2))$ choices. These bounds hold simultaneously with probability tending to one.

* If $f=o(k)$, the combinatorial factor in (3) is $\exp(o(k))$. For any fixed tolerance the first binomial forces $\lambda/k\to1$. Incoming upper tails then give $|W_0|/k\le2^{-e}+o(1)$ and $|W_C|/k\le u+o(1)$. Every $A$ bit needs $(1-o(1))k$ suppliers in $W_C$. Thus $c=0$, and all but $o(k)$ points of $W_C$ carry every $A$ bit. Since $|Z|\le k/2+o(k)$, necessarily $A\in\mathcal X$. Divide the counts in $P,Z$ by $k$ and take a convergent subsequence. The supplier inequalities on $B$ give (1).
* If $f\ge\delta k$ for fixed $\delta>0$, the mean for $W_0$ is at most $L^4 2^{-\delta k}$. For a large enough fixed integer $K(\delta)$ its upper tail there beats the factor $2^s$ and all size choices. Hence $|Z|$ is bounded. The $A$ suppliers in $X$ give $|X|\ge(\tau-o(1))k$ by rescaling the cover constraints.

These alternatives can be used subsequentially. For each fixed tolerance take $f/k$ sufficiently small in the first estimate so that the entropy cost is below the tail exponent. Use rational tolerances tending to zero and fixed rational $\delta>0$ in the second estimate. If witnesses persisted with probability bounded below, one could select increasing sizes satisfying progressively more of these high-probability bounds and pass to a subsequence on which $f/k$ converges.

### A proper point with bounded $Z$

This also treats the outstanding necessity in case 2, where $Z$ is empty. Put $z=|Z|=O(1)$ and mark a proper point $x\in P$. Count $P,x,Z$. The rectangle $P\times(P\cup Z)$ vanishes. Exterior rows cannot miss $P$ and hit $Z$, or meet $P$ exactly at $x$ and miss $Z$. Indeed in the latter case the $B$ hit would be nonempty and incomplete. These disjoint forbidden events have total probability $2^{-k}$. The first moment is at most
$$
 \binom nk k n^z\,2^{-k(k+z)} (1-2^{-k})^{n-k-z}
 \le O(1)\, k\lambda^{k+z} e^{-\lambda}/k!.
$$
This forces $\lambda/k\to1$ uniformly. For clarity, $k$ bigger than $L+\sqrt L+1$ is already excluded. For $k<L-4\log_2 L$ the exponential dominates all the powers, and for $k>L+4\log_2 L$ the factorial suffices. In the remaining window Stirling gives an exponential loss away from ratio one, and at most a polynomial count otherwise.

Conditionally the number of exterior rows missing $P$ is binomial with mean $O(k)$, so is at most a large constant times $k$ with an exponentially small exception. This gives $s=O(k)$ and the same supplier estimate as above, including when $z=0$. Choose $c$ of those rows for $C$. Columns outside $P\cup Z$ are still fresh, and the incoming bound for $W_C$ there gives $|X|\le (u+o(1))k$ after polynomially many choices. Thus $\tau\le u$, forcing $c=0$ and $A\in\mathcal X$. In fact $\tau=1$ means every positive-weight mask contains all of $A$. Also $B\in\mathcal P$ here since only one proper point is possible when $z=0$, and when $z$ is bounded the same supplier count on each $B$ bit forces all but $o(k)$ points of $P$ to carry all of $B$. In particular (1) holds with all weight on $B$.

## 3. The exponential rate

It remains for necessity to treat case 5 with $f\ge\delta k$ and $\mathcal P=\{B\}$. In particular $|Z|$ is bounded. Select $q$ points of $Z$, denoting this subset by $Q$, and $c$ points $C$ of $F$. Define
$$
 S=P\cup C\cup Q,\quad t=k+c+q,\quad U=[n]\setminus S,\quad N=n-t,
 \quad R=P\cup C,\quad H=P\cup Q.
$$
Use $H$ locally for a column set. The rectangle $R\times H$ is zero. Each $U$ row avoids the event “miss $P$ and hit $Q$”. In $U$ let $W$ be the columns missed by $R$, including $X$. These tests inspect three disjoint sets of ordered pairs. The expected number of placements of the three unordered sets satisfying the tests with $|W|=m$ is exactly
$$
 \mu_m=\frac{(n)_t}{k!c!q!}\,2^{-(k+c)(k+q)}
       (1-D2^{-k})^N\,\mathrm{BinMass}(N,u2^{-k};m).
\tag{4}
$$
Here $(n)_t$ denotes a falling factorial.

For the upper bound sum over $m\ge(\tau-o(1))k$. Before the binomial factor the bound is a polynomial in $k,\lambda$ times $\lambda^k e^{-D\lambda}/k!$. The size window gives only polynomial factors and polynomially many sizes. Thus $\ell=\lambda/k$ can be confined to a compact subinterval of $(0,\infty)$ since $1+\ln\ell-D\ell$ tends to minus infinity at both ends. The binomial upper tail gives normalized log bound
$$
 g(\ell)=1+\ln\ell-D\ell-I_+(\tau\mid u\ell),\quad
 I(b\mid v)=b\ln(b/v)-b+v,
$$
where $I_+$ equals $I$ for $b>v$ and zero otherwise. The error is $o(1)$ uniformly on compact subintervals, or one can first decrease $\tau$ by an arbitrarily small fixed amount.

If $\tau D\le u$, the maximum is $-\ln D>0$ at $1/D$. Otherwise differentiation on either side of $\tau/u$ gives the maximum (2) at $\ell_*=(1+\tau)/(D+u)$. A strictly negative maximum excludes all realizations.

### Arithmetic and termination

Write $\tau=a/b$ in lowest terms. The optimal cover is rational by linear programming. In the second regime (2) is equivalent to
$$
          (a+b)^{a+b}u^a\ \ge\ (D+u)^{a+b} a^a b^b .
\tag{5}
$$
At equality any odd prime dividing $a$ or $b$ would divide $a+b$ after clearing powers of two. Thus $\tau=2^s$ for integer $s\ge0$, $b=1$. Since $D+u=(1+a)2^{-a(c+s)/(1+a)}$ is rational, $c+s$ is divisible by $1+a$. Its quotient is positive since $\tau D>u$. For $a\ge4$ this gives $D+u\le(1+a)2^{-a}<1/2$. For $a=1,2$ only quotient one gives $D+u>1/2$. The resulting triples $(\tau,c,q)$ are precisely $(1,2,2)$ and $(2,2,1)$.

The maximum decreases with $q$ since $D$ increases, and is nonincreasing with $c$ and $\tau$ by the tail formula. At $D=1$, $1+\ln\ell-\ell$ has maximum zero only at $\ell=1$. There the tail penalty is strictly positive whenever $\tau>u$, as in case 5. Continuity of the maximum gives a finite cutoff in $q$. For $\tau=1$ and $c\ge1$, put $x=2^c,y=2^q$. The comparison becomes
$$
                   ((y-1)x+y)^2\le4xy^2.
$$
It also holds at the sole boundary $\tau D=u$ in this range. [Lean](../RandomKripke/ThreeLevels.lean) proves this inequality equivalent to $c+q\le4$ for all positive integers $c,q$. In particular $c\ge4$ never works in case 5 for any $\tau$.

## 4. Existence at and above zero rate

We now use (4) as a construction in case 5. Take $n=\lfloor\ell k2^k\rfloor$ for increasing integers $k$, put $v=u\ell$ and use the following choices.

* At any fixed $\ell$ with $g(\ell)>0$, choose $\beta>\max(\tau,v)$ sufficiently close to $\max(\tau,v)$ that $r=1+\ln\ell-D\ell-I(\beta\mid v)>0$. Take $m=\lceil\beta k\rceil$.
* At either equality take $\ell=\ell_*$, $\beta=\tau$ and $m=\lceil\tau(k+\log_2 k)\rceil$. Here $r=0$ and $\beta/v=2$.

Stirling in (4), using $m-\beta k=O(\log k)$ and $N(u2^{-k})^2=o(1)$, gives
$$
 \mu_m=\Theta\big(k^{c+q-1}\exp(kr)(v/\beta)^{m-\beta k}\big).
$$
At the two equalities the polynomial exponent $c+q-1-\tau$ is respectively two and zero. In particular $\liminf\mu_m>0$ in both cases. The logarithmic correction will provide enough suppliers for the exterior rows.

### Second moment for (4)

Let $Y$ count these placements before assigning the individual masks. We prove
$$
                        \mathbb E Y^2\le (1+o(1))\mu_m^2+\mu_m .
\tag{6}
$$
For two independent uniform placements put $h=|S\cap S'|$, $p_h=\Pr(|S\cap S'|=h)$. Normalize pair probabilities by the square of the single probability. The two forced rectangles can save at most $h^2$ bits.

**Small overlaps, $h\le k/2$.** Conditional on both forced rectangles, outside $S\cup S'$ the row tests use only arrows into this union. The column counts use arrows in the opposite direction. Drop the row tests on the symmetric difference. This loses a factor $1+o(1)$ because only $O(k)$ rows were dropped. On each remaining row the probability of violating both tests is at most $2^{-2k+h}$, by missing both cores. Thus the row contribution to the ratio is at most $\exp(O(n2^{-2k+h})+o(1))$.

Let $a_0,b_0$ count the columns contributing to $W,W'$ inside the union. These columns lie in $S'\setminus S,S\setminus S'$ respectively. Conditional on the forced zeros, they are independent across target columns and each succeeds with probability at most $2^{-k+h}$. For any fixed $K\ge1$, $\mathbb E K^{a_0+b_0}=1+o(1)$. On each outside column the two indicator marginals are $p=u2^{-k}$ with joint success probability at most $2^{-2k+h}$. For $1\le h\le k/2$ put $\theta=\ln(m/(Np))$, positive and bounded for large $k$. The exponential bound for the two required counts $m-a_0,m-b_0$ is at most
$$
 \exp\{-2\theta m+\theta(a_0+b_0)+2Np(e^\theta-1)+O(n2^{-2k+h})\}.
$$
Indeed expand the joint moment generating function on one column and multiply over independent columns. By Stirling the first and third terms together give the square of the single binomial mass up to a factor $O(k)$. Averaging over the two inside counts, the sum of all these normalized contributions is
$$
           O(k)\sum_{h=1}^{\lfloor k/2\rfloor}(t^2/n)^h2^{h^2}=o(1).
$$

For $h=0$ the two counts outside the union are independent. With $N-t$ trials and count $m-a_0$ the ratio to the original mass is at most $(1+o(1))K^{a_0}$ for fixed large $K$. For $a_0=0$ this follows by deleting $t$ trials, with ratio bounded by $(1-p)^{-t}$. Each decrement multiplies the mass by at most $m/((N-t-m)p)=O(1)$. The same holds for $b_0$. This gives total normalized contribution at most $1+o(1)$.

**Large overlaps away from coincidence.** For $h>k/2$ put $l=t-h$. Drop both exterior conditions entirely at normalized cost $\exp(O(k))$, using the individual masses in (4). With $I_t=\binom nt 2^{-t^2}=\exp(O(k))$ and $I_t^{-1}=\exp(O(k))$,
$$
 p_h2^{h^2}=I_t^{-1}\binom tl\binom{n-t}l2^{-(t+h)l}
 \le I_t^{-1}\big(tn2^{-(t+h)}\big)^l .
$$
The base decays exponentially in $k$. Taking a sufficiently large constant lower cutoff for $l$ makes the sum negligible.

**Bounded $l$.** Condition on success of one fixed placement, including the count $m$ but leaving the identities of $W$ random. There are at most $n^l k^{O(1)}$ partners for each bounded $l$: choose the changes of the underlying set and the two bounded marked subsets. Write
$$
                      i=|R'\setminus R|,\qquad j=|H'\setminus H|.
$$
Both are bounded. Requiring the new rectangle costs at most $O(2^{-(i+j)k})$ conditionally. To see this, the additional zero count is $i(k+q)+j(k+c)-ij$. Bits from old exterior rows into $H$ have the old row restriction, which changes a bound on the specified bounded number of rows by a factor at most $(1-D2^{-k})^{-O(1)}$. For new columns in the old exterior, the old $R$ bits were conditioned on exactly $m$ zero columns. For any bounded prescribed group of $b$ such columns, the chance of being all in $W$ is $(m)_b/(N)_b=O(2^{-bk})$. Conditional on the zero statuses, the other columns are independent nonzero vectors. On any such column requiring zeros on $k-O(1)$ of its bits costs $O(2^{-k})$. Summing over the bounded status patterns gives the asserted cost. All other newly required bits are fresh.

Each new vertex costs at least one new role, so $i+j\ge l$. Strict inequality gives conditional expectation $o(1)$ in total. Equality forces $P'=P$: no new vertex can have both roles, and no retained vertex can gain a role. The $k$ double roles therefore stay on $P$. If $Q'\ne Q$, in each untouched exterior row missing $P$ the extra columns of $Q'\setminus Q$ must also be missed. The old conditional probability of missing $P$ is $2^{-k-q}/(1-D2^{-k})$. The new bits in those rows are fair and these row tests avoid all additional forced entries. Thus there is a further factor $\exp(-\Omega(k))$.

Finally let $Q'=Q$ and $C'\ne C$. Expose the old zero-column statuses on the bounded set of touched exterior columns and condition on the additional zeros. On untouched columns the remaining old count is $m-O(1)$. Given the identities of these old zero columns, they survive independently with probability $2^{-i}$. On every old nonzero column the new success probability is
$$
                  \frac{p(1-2^{-i})}{1-p}.
$$
Indeed the two row sets differ by $i$ replacements. Bits from replacement rows into untouched columns are fresh. The old row restriction used columns in $H$ only. These new tests are independent over untouched columns given the statuses, with total mean at most
$2^{-i}m+(1-2^{-i})vk+o(k)$. Since $i\ge1$ and $v<\beta$, reaching $m-O(1)$ costs $\exp(-\Omega(k))$ by an upper tail. In both changed cases the exponential loss beats $n^l k^{O(1)}2^{-lk}$. The identical placement contributes one to the conditional expectation. This proves (6).

## 5. Turning the sets into a fixed finite image

A successful placement alone does not give the required finite frame. We give a partition with a bounded number of nonempty pieces, constant membership on each piece and the same set of successor pieces for all points of a piece. The projection to pieces, with an arrow for a hit, is then a surjective bounded morphism. All extra random choices below may be made separately for each specified candidate.

### Completion of (4)

Use $C$ as $F$, $Q$ as $Z$ with masks assigned in vertex order according to the demands, and put all of $P$ at mask $B$. Conditional on a specified success, let $E$ consist of the $U$ rows missing $P$, which therefore miss $Q$. Its size is binomial with mean $(\ell 2^{-q}+o(1))k$, independent of $W$. With high probability $E,W$ are disjoint, $|E|=\Theta(k)$, and every $Q$ row hits $P$. Use **all** of $W$ for $X$. Set $V=U\setminus(E\cup W)$. Conditional on the identities of $E,W$, rows of $U\setminus E$ into $P\cup Q$ are independent, conditioned only to hit $P$. The $R$ bits into each column of $U\setminus W$ are independent across columns and uniform nonzero on $R$.

Assign $W$ deterministically given its identities. In the strict case use positive weights on $\mathcal X$ of sum $\beta$ covering each $A$ bit with weight strictly greater than one. Such weights exist by scaling an optimal cover and distributing the remaining slack. Avoid all subset sums equal to one by a small perturbation preserving the total, since $\beta>1$. Round the counts $\beta_M k$ with bounded errors to sum to $m$. At equality take an optimal cover $w$ and counts
$$
                       w_M(k+\log_2 k)+O(1).
$$
Round and shift boundedly to meet the fixed demands also on zero-weight types. Keep those bounded types as individual singletons. Thus every $A$ bit has at least $\log_2 n-O(1)$ suppliers among the linear-sized groups.

Keep $C,Q$ and the bounded $W$ types as singletons. In each of $P,E$ and each linear $W$ type, split by the outgoing bits to these singletons and independent uniform labels from a fixed sufficiently large set. Use only possible vectors, removing forced coordinates. For example $P$ misses all of $Q,W$, and $E$ misses $Q$. Bits into $C$ are fresh. For $W$ sources the conditioning on hitting $P$ does not affect singleton columns. Within each group the labels and unforced bits give independent identically distributed splits. With high probability all resulting pieces have linear size, providing arbitrarily many fixed copies.

Check the arrows between these pieces. $P,C$ miss all active memberships, $E$ misses $P,Q$ and hits every linear $W$ piece with high probability. Each $W,Q$ row hits every linear piece of $P,W,E$ with high probability. For $P$ targets the conditioning to hit $P$ costs a factor at most $(1-2^{-k})^{-1}$ for each such row. Into $E$ the $R$ columns are conditioned nonzero, giving each $P,C$ source a chance at least $1/2$ independently across columns. The other required dense rectangles are fresh. Splits by outgoing singleton bits have left the arrows to linear groups available. A union bound over $O(k)$ sources suffices. Arrows to singleton pieces were recorded or have singleton sources. These checks ensure the prescribed hits on all points outside $V$.

For $V$ use the exact lists of hits on every piece outside $V$. Each row already hits $P$, and the lists are independent across rows. A possible list missing pieces of total size $M$ has probability within fixed factors of $2^{-M}$. Indeed a nonempty piece of size $b$ contributes $2^{-b}$ for a miss and $1-2^{-b}$ for a hit, followed by conditioning on hitting $P$. We need each list either absent or abundant.

* If a list misses a nonempty proper part of the pieces in any one linear group, that contribution is a binomial variable with variance $\Theta(k)$ given the group sizes. Condition on the other splits. By the maximum binomial atom bound, the chance of $|M-\log_2 n|\le8\log_2 k$ is $O(k^{-1/2}\log k)$. Apply this before imposing the high-probability arrow checks. If whole groups only are missed, and $E$ is among them, use the same bound on $|E|$ before fixing the sets. Removing the rare event $E\cap W\ne\varnothing$ leaves the estimate valid.
* Otherwise all $P$ pieces are hit since missing all of $P$ is forbidden. Only unions of whole linear $W$ types and boundedly many singletons are missed. In the strict case all these sums are separated from $\log_2 n$ by order $k$. At equality the only close sums have total cover weight one, hence $M=k+\log_2 k+O(1)=\log_2 n+O(1)$.

There are only a fixed number of lists. Each close list at equality has probability $O(1/n)$ per row. Each violation of a required $A$ bit also has probability $O(1/n)$ by the supplier lower bound. Suppress all of these events in $V$ at joint probability bounded below by $(1-K/n)^n$ for a fixed $K$ and large $n$. No independence **between** different forbidden events in the same row is needed. For all remaining lists the separation implies expected size either $O(k^{-8})$ or $\Omega(k^8)$. Markov's inequality and binomial concentration give absence or size above $k^3$ with high probability. These estimates hold before suppression and hence still hold jointly with it at positive probability. Every $V$ row now hits $J$.

Use one piece per present list and split the abundant all-hit list further for the demand on $O$. All rows hit every resulting $V$ piece with high probability. Indeed the lists used only columns outside $V$. Into $V$ the bits from $R$ are conditioned nonzero on $R$ independently by column, and the remaining bits are fresh. The miss bounds $2^{-\Omega(k^3)}$ beat even $n$ sources. This completes the partition.

### The single proper mask in case 2

Use the [one-mark second moment](INDEPENDENT_TESTS.md#4-counting-the-unique-omission) with independent $P$, one mark $x\in P$ and no exterior row meeting $P$ precisely at $x$. Take
$$
                n=\left\lfloor 2^k(k+\tfrac12\sqrt{k\ln k})\right\rfloor .
$$
The count concentrates. Give $x$ the unique proper mask and use $B$ on $P\setminus\{x\}$. Outside $P$ let $E$ be the rows missing $P$ and $W$ the columns missed by $P$. They are independent and disjoint with high probability. Their counts are binomial with means $(n-k)2^{-k}/(1-2^{-k})$ and $(n-k)2^{-k}$ respectively. With high probability both exceed $k+\frac14\sqrt{k\ln k}$ and are $O(k)$. Use $W$ for $X$, with all but a bounded number at mask $A$. Keep the exceptions as singletons.

Use the preceding completion with no $C,Q$, one additional singleton $x$ and linear group $P\setminus\{x\}$ in place of $P$. The full-hit rows are conditioned to hit this unmarked group, leaving the bit into $x$ fair. The arrow checks are unchanged with zero arrows from $P,E$ into $x$. A potential near sum with a partial group is excluded by the same atom bound. Whole-group misses can use only $E$ and the large $W$ group apart from bounded terms, and each of those exceeds $\log_2 n+8\log_2 k$ for large $k$. Thus no critical lists need suppression.

### The linear program in case 4

Take $n=k2^k$ with $P$ independent and exactly $e$ outside points $E$ missing $P$. Use the [fixed exterior layer count](COLOUR_CAPACITY.md#4-a-counting-lemma-for-the-remaining-constructions), which concentrates for $e\ge1$. For a specified successful choice put $T=P\cup E$ and among the remaining columns let $W_0$ be missed by $T$ and $W_1$ missed by $P$ but hit from $E$. The two probabilities are $b2^{-k},(1-b)2^{-k}$ with $b=2^{-e}$. For any fixed large $K$, with probability bounded below both sizes exceed their leading means $bk,(1-b)k$ respectively by between $K\sqrt k$ and $2K\sqrt k$. This follows from the bivariate normal limit for the multinomial counts, whose covariance divided by $k$ tends to zero and whose marginal variances divided by $k$ tend to $b,1-b$.

Use $W_1$ entirely for mask $A$ in $X$. In $W_0$ allocate the leading weights from (1) to $Z$ and the remaining weight $b-\sum z_N$ to $X$ at mask $A$. In detail, assign independent labels in $P$ with expected counts $(k-|\mathcal P|\sqrt k)p_M+\sqrt k$. Assign independent labels in $W_0$ with expected counts equal to $k$ times the leading weights plus the surplus $(|W_0|-bk)/(|\mathcal X|+|\mathcal Z|)$ on each mask of $\mathcal X,\mathcal Z$, including the zero-weight masks. These are valid probabilities after division by the corresponding group size.

For every $B$ bit supplied by some $Z$ mask the expected supply exceeds $k$ by at least $(K/(|\mathcal X|+|\mathcal Z|)-|\mathcal P|)\sqrt k$. Every other $B$ bit lies on all of $P$. For $A$ all the leading mass of $W_0$ and all of $W_1$ supply each bit. Choose $K$ large. Chebyshev and the finite union bound give at least $k+\sqrt k$ suppliers for every bit except those already forced by hitting $P$, simultaneously with probability bounded below. This explains the restriction to $\mathcal Z_A$ in (1) even at equality.

Keep $E$ as individual points and split $P,W_0,W_1$ by membership, outgoing bits to $E$ and auxiliary uniform labels as in the [simultaneous-hit construction](JOINT_HITS.md#4-realizing-the-budget-including-equality). Every piece has size $\Omega(\sqrt k)$ with high probability. The $E$ columns are fresh, $P$ misses $P,W_0,W_1$, and $E$ misses $P,W_0$ and hits every piece of $W_1$ with high probability by the independent nonzero vectors on $E$. Hence $E$ hits exactly $A$. The $W$ rows hit every piece in the three groups with high probability. The remaining rows hit $P$ by construction and hit every required bit with high probability by the supplier reserve.

For their lists use the preceding argument. Any nonempty proper selection of pieces in one group has a binomial count of variance $\Omega(\sqrt k)$ before conditioning on the supplier event, so the near-window probability is $O(k^{-1/4}\log k)$. A whole-group miss cannot include $P$. Each $W_i$ separately has size bounded away from $k$ by a fixed fraction of $k$, while together they exceed $k+2K\sqrt k$ up to rounding. Thus there are no close lists with high probability. Into the remaining columns only nonzero vectors on $P$ are prescribed. The final arrow check follows as before.

### Positive limsup

In all three constructions the conditional completion probability is bounded below uniformly for a specified initial candidate. If $Y'$ counts completions, counting at most one per candidate, then $\mathbb E Y'\ge\gamma\mathbb E Y$ for some fixed $\gamma>0$ and $\mathbb E[(Y')^2]\le\mathbb E[Y^2]$. Cauchy–Schwarz and (6), or the cited concentration estimates, give probability bounded below for existence. This avoids treating a candidate selected after seeing the frame as typical. Only finitely many labelled targets can result for the given demands since all partitions have boundedly many pieces. Some fixed target therefore occurs with positive limsup. This proves the classification.

## 6. Consequence for the almost sure logic

For each fixed test count and finite auxiliary palette, demand one point per distinct auxiliary colour occurring on each row. There are only finitely many possibilities. The union of all zero cases is negligible. For any remaining assignment use a positive image with the corresponding demands, put the required colours on distinct points and repeat an allowed colour of the row on any excess points. This proves the coloured transfer property under the restriction of Section 1.

For fixed $A,J$, the guard specifies the membership union, existence of each hit level, and the allowed memberships at each level. It uses the listed operands, their local diamonds, Boolean operations and the universal modality. For an operand list closed under all local tests appearing in it, the theorem `level_guard_fmp` turns coloured transfer into the following implication. If the guarded formula is outside the almost sure logic, it fails on a fixed finite frame validating the entire almost sure logic. The same holds for the disjunction of the allowed guards as antecedent, by finiteness. The probability input to this implication, including the endpoint of (6), remains a hand proof. Unrestricted FMP and the general three-test problem remain open here.

### Finite decisions

Use the [Boolean search with row demands](PAIR_CAPACITY.md#6-from-arbitrary-demands-to-the-logic). The [script](../experiments/three_levels.py) accepts `--rows` with any finite bit width. Each triple gives membership mask, hit mask and positive demand. In the returned alternatives each list gives upper bounds on the displayed rows, with other rows unrestricted. For (1) discard from the weight calculation any $P$ mask missing a bit outside the union of $\mathcal Z_A$ on $B$: such a mask must have weight zero. Minimize total $Z$ weight as in [the preceding solver](../experiments/joint_hits.py). For case 5 find the last allowed $q$ by integer comparisons and distribute this sum among the $Z$ types. A finite union of coordinate bounds suffices.

The `--query` search uses two or three named operands. Its implicit guard allows **any** $A,J$ as in Section 1. Only listed operands may occur under a local diamond. A negative validity answer includes a labelled row certificate. Construction of the finite graph is existential. For three named tests the [census](../experiments/results/three_levels.json) is as follows, counting ordered masks and including syntactically admissible but inconsistent tables.

| Exact supports | Count |
|---|---:|
| Zero even at one copy per row | 9,414 |
| Free | 3,378 |
| One proper point in case 2 | 6 |
| Joint bound $c+q\le4$ in case 5 | 18 |
| **Total** | **12,816** |

The 18 supports have a singleton $A$, a pair $B$, and a choice of which of the two $B$ bits occurs in $Z$. The masks carrying that bit in $Z$ can omit $A$, include $A$, or occur in both forms. If both occur then $q\ge2$ and its distribution matters when listing the maximal coordinate bounds. The last two rows in the census count supports with positive but restricted demands.

Run from the repository root or the extracted review directory, with Python 3.11+ and Lean 4.36.0 for the first command.

```sh
python experiments/verify_three_levels.py --replay
python experiments/three_levels.py
python experiments/three_levels.py --rows '[[0,0,2],[0,1,1],[0,7,1],[6,0,1],[1,7,1],[2,7,2]]'
python experiments/three_levels.py --rows '[[0,0,2],[0,1,1],[0,7,1],[6,0,1],[1,7,1],[2,7,3]]'
python experiments/three_levels.py --query '{"tests":["p","q","r"],"formula":["not",["and","p",["not",["dia","p"]]]]}'
```

The two row queries differ only in the final demand and give positive and zero respectively. The audit compares all 68 two-test supports with the pair solver and all 540 three-test supports using at most three memberships with the earlier reduction. It tests the integer comparisons, both equality cases, the linear program with and without an eligible mask, and formulas encoding $(1,3),(2,2),(3,1),(2,3)$. It also checks the probability factors of (4) at fixed sets on all 65,536 labelled directed frames of order four. These finite checks do not establish the asymptotic estimates.
