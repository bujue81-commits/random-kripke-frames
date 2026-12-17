# A missing cycle with all marker patterns available at one or more columns

This lemma supplies the probability estimate in the [depth refinement](NONFINITE_AXIOMATIZABILITY.md#5-exact-variable-and-depth-bounds) and in the [proper quotient argument](MARKED_CYCLE_QUOTIENTS_ZH.md). It can be read independently of the marked-cycle counting theorem. Research draft, pending independent review.

## Statement

Fix \(0<p<1\), \(t\ge0\) and \(r\ge2\). There are \(t\) mark labels with arbitrary internal relation, \(r\) cycle labels \(G_1,\ldots,G_r\) with cyclic indices, and external labels. All rows hit all external labels. Marks hit every cycle label. A cycle row \(G_i\) misses all marks and exactly one cycle label \(G_{i+1}\).

Choose a nonempty set \(I\subseteq [r]\). The external labels consist of the following profiles, each with an arbitrary fixed positive multiplicity.

* For each subset of marks, a row hitting exactly those marks and all cycle labels.
* For each \(i\in I\) and each subset of marks, a row hitting exactly those marks and all cycle labels except \(G_i\).

There are no other external profiles. Write \(M\) for the largest multiplicity.

**Lemma.** With high probability the labelled random frame with all ordered edges independent of probability \(p\), including loops, maps onto this target by a bounded morphism.

In particular, adjoining to the centred missing cycle an extra universally receiving point that misses just one cycle point suffices. Here \(t=0\) and \(|I|=1\).

## 1. Choice of sizes

Write \(\rho=1-p,\ B=1/\rho,\ L=\log_B n,\ \eta=\min(p,\rho)^t\). Fix a sufficiently large constant \(K>1\) so that \(K\eta>4M\) and
\(\ln K> (r+(r-1)t)\ln B+1\). Choose
\[
 b_i=\left\lceil\log_B\frac{n}{c_i L}\right\rceil,\qquad
 c_i=\begin{cases}BK&i\in I,\\1&i\notin I.\end{cases}
 \qquad \lambda_i=n\rho^{b_i}.
\]
Thus \(b_i=L-O(\ln L)\le L\) eventually, and \(\lambda_i/L\in(c_i/B,c_i]\).

A choice consists of distinct singleton marks and disjoint labelled cycle sets of sizes \(b_i\), all disjoint from the marks. Their union is the support \(S\) of size \(T=t+\sum b_i\). Test just the columns in \(S\). On the support require the exact row profiles into \(S\). Outside it, each row must hit every cycle set or miss just one, with index in \(I\). Its mark pattern is unrestricted. Call a passing choice good and let \(X\) count good choices. The one-row outside probability is
\[
 P=1-\sum_{i\notin I}\rho^{b_i}+O(L^2/n^2).
\]
Inside the support the prescribed absent bits cost \(\rho^{\sum b_{i-1}b_i+t\sum b_i}\) apart from a positive constant \(C\) for the internal mark matrix. Required cycle hits cost \(1-O(L^2/n)\) by the union bound on the remaining bits. Thus
\[
 \mathbb E X=(1+o(1))\, C
 \frac{(n)_T}{\prod b_i!}\rho^{\sum b_{i-1}b_i+t\sum b_i} P^{n-T}.
\]
Here \((n)_T\) is the falling factorial. Using \(n^{\sum b_i}\rho^{\sum b_{i-1}b_i}=\prod\lambda_i^{b_{i-1}}\) and Stirling's estimate gives
\[
 \frac{\ln \mathbb E X}{L}
 =\sum_i(1+\ln(\lambda_i/L))-
    \sum_{i\notin I}\lambda_i/L -(r-1)t\ln B+o(1).
\]
Each term for \(i\notin I\), including its subtraction, is at least \(-\ln B\). Each for \(i\in I\) exceeds \(1+\ln K\). Hence \(\mathbb E X\ge e^{\epsilon L}\) for some fixed \(\epsilon>0\) eventually.

## 2. Second moment

Two choices with disjoint supports read disjoint columns, hence are independent. Two independent uniform choices have probability at most \((C_0 L^2/n)^w\) of overlap size \(w\ge1\), by a union bound over specified common points. Constants below can depend on the fixed target and \(p\).

**Small overlaps.** For \(1\le w\le L/2\), the ratio of joint to product success probabilities is at most \(O(1)B^{w^2}(1+o(1))\). Indeed the common forced bits lie within the intersection square. Only a bounded number of prescribed ones occur in the mark matrices, so their possibly different cost is absorbed by the constant. Drop the positive cycle hits and the outside tests on rows inside the union, at relative cost \(1+o(1)\). On a row outside both, simultaneous failure entails missing one cycle set of each choice, with probability \(O(L^2 B^w/n^2)\). Thus the outside joint probability is at most \(P^2+O(L^2 B^w/n^2)\) per row, which costs \(1+o(1)\) over all rows. The normalized contribution is bounded by a constant times
\(\sum_{w\ge1}(C_0 L^2/\sqrt n)^w=o(1)\).

**Larger overlaps.** Let \(u_{ij}=|G_i\cap G'_j|\) for the two selections of cycle sets, and put
\[
 A=\sum_{i,j}u_{ij}u_{i+1,j+1},\qquad \Delta=Lw-A.
\]
The shared forced cycle bits number exactly \(A\). Dropping the outside tests and allowing for all mark bits bounds the ratio by \(B^{A+O(L)}\), since \(P^n=e^{-O(L)}\). On overlaps with \(\Delta\ge C_1 L\log_B L\) multiply by the overlap bound. The resulting \(B^{-\Delta+O(L)}(C_0 L^2)^w\) sums to \(o(1)\) for \(C_1\) sufficiently large, as \(w\le T=O(L)\).

For the remaining \(w>L/2\) use
\[
 \Delta=L(w-\sum u_{ij})+\sum u_{ij}(L-u_{ij})
       +\tfrac12\sum(u_{ij}-u_{i+1,j+1})^2 .
\]
All terms are nonnegative. Every cell is \(O(\ln L)\) or \(L-O(\ln L)\). There must be a large cell since only \(2t\) common points at most can be outside these intersections. Its simultaneous successor must be large by the square term. Each row and column has sum at most \(L\). Consequently, up to cyclic rotation, every cycle set retains all but \(O(\ln L)\) points.

Fix a first good choice and condition on its success. The second support has \(\ell=O(\ln L)\) new points. Apart from at most \(n^\ell\) ways to choose them, the rotation, the old exceptional points and all their new roles have at most \(\exp(O((\ln L)^2))\) possibilities. A new cycle point requires absent edges from its retained predecessor set and to its retained successor set. These are opposite directions even for \(r=2\). A new mark needs absent edges from every retained cycle set. Thus each new point forces at least \(2L-O(\ln L)\) distinct absent bits between itself and retained points, disjoint across new points. Incoming bits to new points are fresh. In each new row the first outside test has probability \(P\ge1/2\), costing at most a factor two on conditioning. These row tests are independent.

The conditional expected number of such second choices, counting the same support with the trivial bound, is at most
\[
 e^{O((\ln L)^2)}
 \sum_{\ell=0}^{O(\ln L)}(2n B^{-2L+O(\ln L)})^\ell
 =e^{O((\ln L)^2)}=o(\mathbb E X).
\]
Multiplication by \(\mathbb E X\) finishes the near-coincidence bound. We conclude \(\operatorname{Var} X=o((\mathbb E X)^2)\).

## 3. Completion

Conditional on any fixed choice passing its tests, outside rows remain independent. Every external profile missing \(G_i\) has expected population at least
\((1-o(1))\eta\lambda_i\ge(4-o(1))ML\), using the independent mark pattern and the required hits on other cycle sets. Each profile hitting all cycle sets has expected population of order \(n\). By binomial concentration all populations exceed \(2ML\) with high probability. Split each as evenly as possible among its copies, using only the exposed data and vertex order. Every external fibre then has at least \(3L/2\) points eventually. All columns in these fibres are still fresh, so the probability any required hit fails is \(O(n\rho^{3L/2})=o(1)\).

Thus the expected number of good choices failing completion is \(o(\mathbb E X)\). Markov's inequality and Section 2 give at least one completed choice with high probability. It has nonempty fibres and precisely the prescribed successor images, proving the lemma.
