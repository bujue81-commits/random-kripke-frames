# All loopless noncentral digraphs: biased model and critical regime

Status: internal hand proof, not Lean-formalized, independently refereed or novelty-checked. This removes the orientation restriction in ORIENTED_CENTRAL_SECOND_ORDER_RATE.md and also treats fixed non-fair edge probabilities. In the critical case the logarithmic estimate alone does not imply convergence to zero; a separate Poisson bound does.

## Theorem

Fix an integer r>=1, and any loopless directed graph D on 1,...,r, allowing both opposite arrows between distinct vertices. Let e be its number of arrows and let F(D) be obtained by adding a reflexive vertex 0 with all arrows from and to every vertex. Let G_m have m labelled vertices and independently present ordered edges (including loops) with fixed probability theta in (0,1). Put

    rho=1-theta, B=1/rho>1,
    L=log_B(m), b=L-log_B(L),
    q=r^2-e, d=q-r=r(r-1)-e>=0.

Let X_m count all surjective bounded morphisms onto F(D), Z_m count the weaker surjective witnesses requiring only forbidden noncentral edges and central-to-noncentral hits, and p_m=P(X_m>0). For every fixed D and theta,

    log_B p_m = -d b^2 + O_{D,theta}(L),
    log_B E[X_m] = -d b^2 + O_{D,theta}(L),
    log_B E[Z_m] = -d b^2 + O_{D,theta}(L).

Equivalently the logarithms are -d L^2+2d L log_B L+O(L). If d=0 (all distinct noncentral pairs have both arrows), then additionally

    p_m <= E[X_m] <= E[Z_m] = O_{r,theta}(L^(-r/2)).

Thus p_m tends to zero for every target in the stated class, including the critical case. Section 7 gives an asymptotic equivalent for the existence probability in the critical lattice windows.

For theta=1/2 the logarithms are base 2. Noncentral loops, varying theta, and growing r are excluded. Characteristic-formula and almost-sure-logic consequences still require the exact Jankov-Fine convention; no classification of K^as is claimed.

## 1. Exact probabilities

Fix a surjection with positive fibre sizes a_0,...,a_r, S=sum_{i>=1} a_i, a_0=m-S. The number Q of forbidden ordered edge coordinates is

    Q=sum_{i=1}^r a_i^2 + sum_{i!=j, i->j absent in D} a_i*a_j.

In particular Q>=sum a_i^2>=S^2/r by Cauchy-Schwarz. The fixed-map full probability and selected-witness probability are respectively

    rho^Q prod_{i->j in F(D)} (1-rho^{a_j})^{a_i},
    rho^Q prod_{j=1}^r (1-rho^{a_j})^{a_0}.

Indeed the forbidden coordinates and every individual required-hit row/fibre block are disjoint, and all coordinates are independent. A hit block of size k has probability 1-rho^k. These formulas do not assert independence between maps. Each size vector has multiplicity m!/(a_0!...a_r!). By linearity and Markov, p_m<=E[X_m]<=E[Z_m].

## 2. Uniform first-moment upper bound

All asymptotic estimates are for sufficiently large m, with constants allowed to depend on D,theta. Set C=8r^2 and b_0=L-3 log_B L.

Large S>C L: the number of maps for fixed S is at most (mr)^S. Since log_B r<=L eventually, their contribution is at most

    B^{2LS-S^2/r} <= B^{-S^2/(2r)}.

Summing at most m possible values of S gives B^{L-C^2 L^2/(2r)}, negligible since C^2/(2r)=32r^3>d.

Small fibre with S<=C L and some a_i<b_0: a_0>=m/2 eventually and m rho^{a_i}>L^3. The corresponding hit factor is at most exp(-L^3/2). There are at most (m+1)(mr)^{C L} maps in this range. Their total contribution is exp(-L^3/2+O(L^2)), negligible.

Main range: S<=C L and all a_i>=b_0. The multinomial is at most m^S/prod_i a_i!, and ln(k!)>=k ln k-k. Since all a_i>=L/2 eventually,

    log_B(multinomial) <= b S+O(L).

For nonnegative real x define

    P(x)=sum_i x_i^2+sum_{i!=j, i->j absent} x_i*x_j-b sum_i x_i.

At x=(b,...,b), P=d b^2. All off-diagonal coefficients are nonnegative. The partial derivative with respect to x_i is

    2x_i + sum_{j!=i} c_ij x_j - b,

where c_ij is the number of absent directed arrows between i and j (0,1,2). On the region x_i>=b_0 for all i, each derivative is >=2b_0-b>0 eventually. Write x_i=max(a_i,b) and delta_i=(b-a_i)_+. Then P(x)>=d b^2. On the segments from a to x each derivative is at most 2(C+r)L, because the total sum is <=(C+r)L. Integrating yields

    P(a)>=d b^2-2(C+r)L sum_i delta_i.

The base-B logarithm of the selected hit product is at most

    -a_0/(ln B) sum_i rho^{a_i}
      <= -L/(2 ln B) sum_{i:a_i<b} B^{delta_i},

using m rho^b=L and a_0>=m/2. Therefore the logarithm of each size-vector summand is at most

    -d b^2+O(L)+L sum_{i:a_i<b}
             [2(C+r)delta_i-B^{delta_i}/(2 ln B)].

The bracket has a finite upper bound on delta_i>=0. The number of size vectors in this range is <=(CL+1)^r, whose log is O(log L). Hence the full selected first moment has log at most -d b^2+O(L).

## 3. Balanced-map expectation lower bound

Choose a=ceil(b), s=ra, a_0=m-s. For large m, a_0>=a and s<=m/2. Restrict to maps M with each noncentral fibre of size a. Their number N=(m)_s/(a!)^r satisfies

    log_B N = r b^2+O(L),

as follows by bounding (m)_s between (m-s)^s and m^s and ln(a!) between a ln a-a and a ln a. Also Q=q a^2=q b^2+O(L). The number of required-hit blocks of a full map is at most (r+1)m, each of size >=a. Since rho^a<=L/m<=1/2 eventually, its success probability is at least

    c_m rho^Q, where c_m=exp(-2(r+1)L),

by ln(1-x)>=-2x for 0<=x<=1/2. Let Y count successful balanced maps; E[Y]>=c_m N rho^Q. This establishes the matching expectation lower bounds.

## 4. Second moment without the orientation hypothesis

For balanced maps f,g, let H_f,H_g denote their forbidden coordinate sets and U_f,U_g their noncentral supports, each of cardinality s. Write k=|U_f minus U_g|. For the i-th f-fibre, write k_i for the number of vertices outside U_g. Every ordered pair inside that fibre is forbidden (looplessness of D), and a^2-(a-k_i)^2>=a k_i such pairs have an endpoint outside U_g. They cannot lie in H_g. Summing over the disjoint within-fibre squares,

    |H_f intersect H_g|<=Q-a*k.

Hence joint success probability is at most rho^{Q+ak}. This weaker overlap inequality holds even when both arrows between noncentral labels are present.

For fixed f, at most binom(s,k) binom(m-s,k) r^s choices of g have the specified k. The decisive improvement is to retain k! rather than upper-bound binom(m-s,k) merely by m^k:

    sum_g P(B_f and B_g)
      <= rho^Q r^s sum_{k=0}^s binom(s,k) (m rho^a)^k/k!
      <= rho^Q (2r)^s exp(m rho^a)
      <= rho^Q (2r)^s exp(L).

Here binom(s,k)<=2^s and the truncated exponential series is at most the full series. In particular the second-moment loss has logarithm O(L) without needing a stronger overlap exponent lambda>1. Summing over f gives E[Y^2]<=N rho^Q (2r)^s exp(L).

By Cauchy-Schwarz,

    p_m>=P(Y>0)>=E[Y]^2/E[Y^2]
        >=c_m^2 N rho^Q (2r)^(-s) exp(-L).

Taking logarithms gives -d b^2-O(L) as required. This and section 2 prove the logarithmic estimates, including when d=0.

## 5. Critical case d=0: a separate Poisson bound

Here e=r(r-1), so all distinct noncentral pairs are bidirectionally adjacent and Q=sum_i a_i^2. The large-support and small-fibre contributions bounded in section 2 are exponentially negligible even relative to L^(-r/2).

On the main range, define lambda_i=m rho^{a_i}. Then using the multinomial bound and 1-x<=exp(-x), the selected summand is at most

    prod_i [lambda_i^{a_i} exp(-lambda_i)/a_i!]
       * exp(S sum_i rho^{a_i}).

Uniformly on this range, S<=CL and rho^{a_i}<=L^3/m, so the correction factor is exp(O(L^4/m))<=2 eventually. The main-range sum is bounded by twice the r-th power of

    T_m=sum_{integers a in [b_0,CL]} exp(-lambda_a) lambda_a^a/a!,
    lambda_a=m rho^a.

We show T_m=O(L^(-1/2)). For all such a, a>=L/2 eventually. Put t_a=lambda_a/a. As a increases by one, t_{a+1}/t_a=rho*a/(a+1)<rho. Hence the interval 1/2<=t_a<=2 contains at most 1+ceil(log_B 4) integers. For these terms, Stirling's lower bound a!>=c sqrt(a)(a/e)^a gives

    exp(-lambda_a) lambda_a^a/a!
       <= c^(-1) a^(-1/2) exp[-a(t_a-1-ln t_a)]
       <= c^(-1) a^(-1/2),

since t-1-ln t>=0 for t>0. For t_a outside [1/2,2], the quantity t_a-1-ln t_a is at least min(ln 2-1/2,1-ln 2)>0 by monotonicity on the two sides of 1. Every such term is O(exp(-c' L)), uniformly; there are O(L) terms. Thus T_m=O(L^(-1/2)).

Combining with the negligible tails proves E[Z_m]=O(L^(-r/2)), hence the same upper bound for p_m. This does not assert that the bound is attained: discrete rounding of the critical fibre scale can be important. In particular, the case r=1 includes the two-point central frame; its almost-sure-validity consequence is known in the literature, and priority for this quantitative bound must be checked.

## 6. Critical first-moment lattice oscillations

The critical first-moment bound is attained in order along one subsequence and is much smaller along another. Section 7 uses the resonant calculation to obtain the existence-probability lower bound.

For integer k tending to infinity, choose m_k to be a nearest integer to k B^k. Use the balanced size vector a_i=k (1<=i<=r). Then lambda=m_k rho^k=k+O(rho^k) and L/k tends to 1. The multinomial factor is (1+o(1))m_k^{rk}/(k!)^r since (rk)^2/m_k tends to zero. The central-to-noncentral hit factor is

    (1-rho^k)^{r(m_k-rk)} = exp(-r lambda+o(1)),

by m_k rho^{2k}->0 and k rho^k->0. All additional full-map hit factors tend to 1: all m_k rows must hit the central fibre of size m_k-rk, and the r(r-1) noncentral directed rectangles require only r(r-1)k row hits of fibres of size k. Hence the contribution of this single size vector to E[X_m] is

    (1+o(1)) [exp(-lambda) lambda^k/k!]^r
      = (1+o(1))(2 pi k)^(-r/2),

by Stirling and lambda=k+o(1). The upper bound of section 5 shows both expectations are Theta(L^(-r/2)) on this subsequence.

In contrast, fix c strictly between 1 and B and choose n_k nearest to c k B^k. The consecutive ratios t_k=n_k rho^k/k and t_{k+1}=n_k rho^{k+1}/(k+1) tend respectively to c>1 and c/B<1. For all sufficiently large k these are bounded away from 1 by a fixed positive distance. Since t_a decreases strictly with integer a, every t_a stays away from 1. Consequently the rate function t-1-ln t has a uniform positive lower bound. Applying the same Stirling estimate as in section 5 to all a in the main range gives T_{n_k}<=O(L exp(-epsilon L)) for some epsilon>0. The two discarded tails are negligible. After absorbing polynomial factors into the exponent there exists delta>0 with

    E[X_{n_k}] <= E[Z_{n_k}] <= exp(-delta L).

Thus the critical first moments have arithmetic oscillations. Markov gives the faster upper bound for p_m on the nonresonant subsequence as well.

## 7. Existence probability in the critical lattice window

In the critical case the target has all arrows except the r peripheral loops. Keep r and theta fixed. Let integer pairs (m,a) tend to infinity with

    q=rho^a,  lambda=m*q,  (lambda-a)/sqrt(a) -> z in R.

Then

    p_m = (1+o(1)) * exp(-r*z^2/2) / [r! * (2*pi*a)^(r/2)].

In particular a~L. The rescaled probability has limsup 1/[r!*(2*pi)^(r/2)] and liminf 0. The proof below is an internal hand argument. The constant and overlap estimates have yet to be verified in Lean or by an independent referee. The single-kernel antecedent is discussed on p. 261 of [Goranko (2020)](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=13). A related overlap calculation for ordinary loopless kernels uses a different absence exponent in §2.5 of [Le Bars (2002), *A Sharp Threshold for a Non-monotone Digraph Property*](https://lebarsj.users.greyc.fr/publications/3tournament.pdf#page=7). Priority for the window statement remains open.

### Balanced maps and the upper bound

Count unordered families S={S_1,...,S_r} of disjoint a-sets. They are the peripheral fibres and the complement is the central fibre. One such family specifies an image event independently of the order on its sets. Write Y for the number of successful families. Let K_S be the event that each S_i has no internal arrows, including loops, and every row outside each S_i hits that S_i. Its probability is

    P(K_S) = rho^(r*a^2) * (1-q)^[r*(m-a)].

The blocks defining this event are disjoint. Conditional on K_S the edges with destination outside the support of S are fresh. Hence the probability of also meeting the full image condition is exactly P(K_S)*(1-rho^(m-ra))^m = (1+o(1))*P(K_S). As m*q^2=o(1), a*q=o(1), and (ra)^2/m=o(1), the exact balanced expectation gives

    E[Y] = (1+o(1)) * [exp(-lambda)*lambda^a/a!]^r/r!.

For an arbitrary successful family, the labelled map count is r! times the unordered family count. In the main range of Section 5 the normalized means t_j=m*rho^j/j decrease by a factor less than rho per unit step. Since t_a tends to 1, all t_j for j != a stay at a fixed positive distance from 1. The Poisson point-mass bound in Section 5 therefore makes the sum of these terms O(L exp(-c L)) for some c>0. The product bound of Section 5 and its two tails show that the probability of an image with any size different from a is o(a^(-r/2)). This establishes the upper bound by E[Y]+o(a^(-r/2)).

### Conditional overlap bound

Fix a family S and consider a candidate T of r disjoint a-sets. Temporarily order both families and put h_ij=|S_i intersect T_j|. Call a T_j close to S_i if h_ij>3a/4. A close match is unique in both directions by disjointness. Let u be the number of unmatched T_j. The forbidden squares from T add a total of

    sum_j D(T_j),  where D(T_j)=a^2-sum_i h_ij^2,

new absent coordinates to the S-squares. All forced absences have their first endpoint in the union of the two supports. They use coordinates disjoint from the hit tests on rows outside this union.

For a fixed outside row, let A be the event of hitting every S_i, and M_j the event of missing T_j. The exact conditional probability is

    P(M_j | A) = q * prod_i (1-rho^(a-h_ij)) / (1-q)^r.

Indeed after forcing the row to miss T_j, the remaining pieces S_i minus T_j are disjoint. For an unmatched T_j the right-hand side is at least q*(1-r*rho^(a/4)). For j != k, disjointness of T_j and T_k gives P(M_j and M_k | A) <= q^2/(1-q)^r. The order-two Bonferroni bound over unmatched T_j now bounds the chance of hitting all of them given A by 1-u*q+O_r(q*rho^(a/4)+q^2). Ignore the close-match hit tests and all the row-hit tests within the union of supports. The omitted S row-hit factors cost at most (1-q)^(-2*r^2*a)=1+o(1) when dividing by P(K_S). The outside-row hit tests are independent across rows and m*(q*rho^(a/4)+q^2)=o(1). With at least m-2ra outside rows this proves, uniformly in T,

    P(K_T | K_S) <= (1+o(1)) * exp(-u*lambda) * prod_j rho^D(T_j).

### Sum over alternatives to S

For a close T_j differing from its matched S_i in k elements, 0<=k<a/4. Its overlaps with the other S_i have sum at most k, so D(T_j)>=a^2-(a-k)^2-k^2=2k(a-k). For each fixed matched S_i the contribution of k=0 is 1. For k>=1 the choices and weights sum to at most

    sum_(1<=k<a/4) binom(a,k)*binom(m-a,k)*rho^[2*k*(a-k)]
      <= sum_(k>=1) (a*m*rho^(3*a/2))^k = o(1).

Here a*m*rho^(3*a/2)=a*lambda*rho^(a/2) tends to zero. For an unmatched T_j let H be its total overlap with the support of S. Since every h_ij<=3a/4 we have sum_i h_ij^2 <= (3a/4)*H. For a uniformly sampled a-set V, the probability that H=h is at most binom(ra,h)*(a/m)^h. This is a union bound over h-subsets of the support, using (a)_h/(m)_h <= (a/m)^h. Thus the weighted sum for an unmatched set is at most

    exp(-lambda)*binom(m,a)*rho^(a^2)
      * sum_(h>=0) (r*a^2*rho^(-3*a/4)/m)^h
      = (1+o(1))*exp(-lambda)*lambda^a/a! = O(a^(-1/2)).

The geometric ratio tends to zero because m=lambda*rho^(-a). To sum the conditional bound, allow each ordered T slot to choose its close match or remain unmatched. There are at most (r+1)^r specifications. Dropping disjointness in each resulting product of sums only increases the upper bound. If a specification has any unmatched slot it contributes O(a^(-1/2)). If all slots are close, every allowed T distinct from S has at least one close slot with k>=1, which gives o(1). The case of all exact matches is precisely S as an unordered family and is excluded. Therefore sum_(T != S) P(K_T | K_S)=o(1) uniformly in S.

Summing over S gives E[Y(Y-1)] <= sum_S P(K_S) * o(1) = o(E[Y]). Bonferroni then yields P(Y>0)=(1+o(1))*E[Y]. Finally Stirling's formula with lambda=a+z*sqrt(a)+o(sqrt(a)) gives exp(-lambda)*lambda^a/a! ~ exp(-z^2/2)/sqrt(2*pi*a), proving the window formula. The same factorial moment makes P(Y>=2)=o(p_m). Together with the off-size upper bound, this shows that conditional on existence there is with probability 1-o(1) exactly one successful partition up to permuting the peripheral labels.

### Rescaled limsup and liminf

Choose a fixed epsilon in (0,1) small enough that rho*(1+epsilon)<1-epsilon. Among main-range j there is at most one t_j in [1-epsilon,1+epsilon], and all other point masses sum to O(L exp(-c_epsilon L)). If the interval contains t_j then j=L-log_B L+O(1), and the corresponding mass is at most (1+o(1))/sqrt(2*pi*L) by Stirling and t-1-ln(t)>=0. The correction factor in Section 5 is 1+o(1) uniformly. Divide the selected expectation bound by r! to obtain the limsup upper bound. The window formula at the nearest integer to a*B^a, with z=0, attains it. The nonresonant subsequence of Section 6 gives the liminf 0.

The finite row-miss formula, absence-square deficit and Bonferroni inequality can be checked by exact rational enumeration in [`experiments/critical_kernel_overlap_audit.py`](../experiments/critical_kernel_overlap_audit.py).

## 8. Further work

- Noncentral looped vertices remain outside this proof. In particular F0001 and F1001 are not covered.
- Section 7 handles the critical family with only missing peripheral loops. Sharp rates between its lattice windows, critical missing-arrow patterns with off-diagonal entries, and the order-L coefficient in the noncritical regime remain open here.
- Audit novelty against the literature and obtain independent review.
- Existing Lean CI blocker remains; no claim of machine verification. The fixed-coordinate probability and factorial-based overlap sum are good formalization targets.
