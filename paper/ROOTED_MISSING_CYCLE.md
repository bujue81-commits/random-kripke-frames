# Hiding exceptional rows from one designated point

Research draft. This is an auxiliary estimate for the [exact depth bound in the basic language](NONFINITE_AXIOMATIZABILITY.md). It is unnecessary for the non-finite axiomatizability theorem.

Let \(D_m\) have a centre \(c\) and \(m\ge2\) peripheral labels with all edges except the cyclic gaps \(j\to j+1\). Fix a peripheral label \(i\), any label \(w\) (possibly the centre), and an edge probability \(0<p<1\). Write \(\rho=1-p,\ B=1/\rho\). Edges on the labelled source are independent, including loops.

**Lemma.** Along \(n=\lfloor sB^s\rfloor\), \(s\to\infty\) through integers, with probability tending to one there is a partition into nonempty ordinary classes \(A_j\) of size \(s\) for the peripherals, a nonempty ordinary centre class \(C\), and a possibly empty exceptional set \(Z\), with some \(x\) in the ordinary class of \(w\), such that

1. on ordinary columns every ordinary row has precisely the hit pattern prescribed by \(D_m\),
2. an exceptional row hits all ordinary classes except \(A_i\), which it misses,
3. \(x\) has no successor in \(Z\).

Other rows may hit or miss \(Z\) without restriction. In particular this is a statement about a pointed model construction. It does not require a bounded morphism onto a frame having \(Z\) as one more label.

## 1. The cost of hiding the exceptions

For every selection of ordered disjoint \(A_j\) put \(S=\bigcup A_j\). Take \(x\) deterministically as the least point in \(A_w\) if \(w\ne c\), otherwise the least point outside \(S\). Selection uses no random bits. Test the following.

* Rows in \(S\) must have the exact cycle pattern into \(S\). When \(w=c\), require \(x\) to hit every \(A_j\).
* For every \(y\notin S\cup\{x\}\), require hits on all \(A_j\), \(j\ne i\). If it misses \(A_i\), require \(x\not R y\).

The latter tests read the row into \(S\) and one bit in column \(y\), all disjoint over these rows and from the first tests. Set \(q=\rho^s,\ e=\mathbf1_{\{w=c\}}\). The outside pass probability is
\[
 P=(1-q)^{m-1}(1-pq).
\]
The factor \(1-pq\) comes from forbidding a missed column together with visibility from the designated point. Counting passing selections by \(X\) gives
\[
 \mathbb E X=\frac{(n)_{ms}}{(s!)^m}\rho^{ms^2}
 (1-q)^{ms(m-1)+em}P^{n-ms-e}
 \sim (2\pi s)^{-m/2}\exp((1-p)s).
\]
Indeed \(nq=s+O(q)\) and \(nq^2=o(1)\). The expectation grows exponentially for every fixed \(p<1\).

## 2. Dependence through the designated rows

Consider two choices of sizes \(s\) per label. Denote the second by primes and set \(a=|S\cap S'|\). Over uniform independent choices the probability of exact overlap \(a\) is at most \((K_0s^2/n)^a\), by the union bound on specified common vertices. The following estimates are uniform in the positions of \(x,x'\), including \(x=x'\).

For \(0\le a\le s/2\) retain the forced cycle rectangles and the outside tests on rows \(y\notin S\cup S'\cup\{x,x'\}\). Discarding the remaining requirements costs \(1+o(1)\) in the product of single probabilities, because only \(O(s)\) outside tests and \(O(s)\) positive hits are discarded. The forced rectangles have at most \(a^2\) common bits. In the retained outside rows simultaneous failure implies missing at least one entire set of each selection, with probability at most \(m^2q^2 B^a\). This bound applies even when the visibility bit \(xRy\) is shared. Each row therefore passes jointly with probability at most \(P^2+m^2 q^2 B^a\). These paired tests are independent across \(y\) and independent of the rectangles. All visibility bits have columns outside both supports, and neither designated row is tested as \(y\).

Since \(nq^2 B^{s/2}=o(1)\), the joint probability divided by the product is at most \((1+o(1))B^{a^2}\). In particular disjoint supports contribute at most \(1+o(1)\) to the normalized second moment without any assertion of exact independence. The positive small overlaps contribute at most
\[
 (1+o(1))\sum_{a\ge1}(K_0s^2 B^{s/2}/n)^a=o(1).
\]

For \(a>s/2\) put \(u_{jk}=|A_j\cap A'_k|\) and \(H=\sum u_{jk}u_{j+1,k+1}\). Drop all outside tests and positive hits. Shared forced bits number exactly \(H\), so the joint to product ratio is at most \(B^{H+O(s)}\). Multiplication by the overlap bound gives \(B^{-(sa-H)+O(s\ln s)}\). The part with \(sa-H\ge K_1 s\ln s\) sums to \(o(1)\) for \(K_1\) large enough. For the rest,
\[
 sa-H=\sum u_{jk}(s-u_{jk})
           +\tfrac12\sum(u_{jk}-u_{j+1,k+1})^2.
\]
Every entry is \(O(\ln s)\) or \(s-O(\ln s)\). At least one large cell exists, and its simultaneous successors are large. Row and column sums are at most \(s\). Hence after rotation the sets coincide except at \(O(\ln s)\) positions.

Condition on the first selection passing. A second near-coincident selection with \(\ell\) new points has at most \(n^\ell\exp(O((\ln s)^2))\) possibilities, by listing the exceptional old points and changed roles. Its root is already determined. For each new point keep just the required absent edges from the retained predecessor and to the retained successor, **omitting the first root \(x\) from both retained sets**. At least \(2s-O(\ln s)\) distinct bits remain per point, even for \(m=2\).

* Incoming bits from retained points to the new point are fresh. The only previously tested outside-column bits have row \(x\), which was excluded.
* Outgoing bits to retained points are subject to the first outside test on that new row. Its probability is \(P\ge1/2\) eventually. If the new point is itself the first centre root, its test into \(S\) instead has probability \((1-q)^m\ge1/2\). Those bits are separate from its visibility bits outside \(S\).

These bounds multiply over new points by the disjoint row tests of Section 1. Thus the conditional expected number of near-coincident second selections is at most
\[
 e^{O((\ln s)^2)}\sum_{\ell=0}^{O(\ln s)}
     (2nB^{-2s+O(\ln s)})^\ell=o(\mathbb E X).
\]
This includes equal supports with the trivial probability bound. Averaging proves \(\mathbb E X^2/(\mathbb E X)^2\le1+o(1)\).

## 3. The centre column

Among passing selections take \(Z\) to be the outside rows missing \(A_i\), and put \(C=[n]\setminus(S\cup Z)\). For each fixed selection conditional on passing, the indicators of membership in \(Z\) on ordinary outside tests are independent with probability \(\rho q/(1-pq)\). Thus \(\mathbb E(|Z|\mid\text{pass})=O(s)\). The expected number of passes with \(|Z|>n^{1/2}\) is \(o(\mathbb E X)\), so the second moment and Markov's inequality give a pass with \(|Z|\le n^{1/2}\) with high probability.

With high probability every vertex in the original random frame has outdegree at least \(pn/2\), by a binomial bound and a union bound. This event ensures every row hits \(C\) for **any** such selection, since \(ms+n^{1/2}<pn/2\) eventually. It avoids treating the partially exposed centre column as fresh. This proves the lemma.
