# Exact small-n enumeration

The script `experiments/exact_random_frames.py` exhaustively enumerates all labelled directed relations, including loops, and checks every surjection to each target frame using the forth and back conditions.

| n | Target | Source relations admitting a map | Total source relations | Surjective maps summed over all sources |
|---:|---|---:|---:|---:|
| 3 | F0001 | 6 | 512 | 6 |
| 3 | F1001 | 3 | 512 | 6 |
| 4 | F0001 | 1,332 | 65,536 | 1,332 |
| 4 | F1001 | 787 | 65,536 | 1,620 |

The final column is the exact total number of surjective bounded morphisms, summed over every source relation. Dividing it by the total number of source relations gives the exact first moment \(\mathbb E X_n\). For n=3 and n=4 these values agree with the log-stable partition-sum script `experiments/expected_partition_sum.py`.

These are exact finite counts, not Monte Carlo estimates. They do not establish any asymptotic limit. The quotient audit, exact source-frame enumeration, and first-moment numerical audit are run in GitHub Actions.

## Five labelled source vertices

There are 33,554,432 possible ordered relations, including loops. The reproducible script `experiments/five_vertex_counts.py` counts accepting source graphs using two independently structured algorithms. A prefix dynamic program intersects the masks of surjections surviving each source row and accumulates edge-count polynomials. A second algorithm generates all compatible row choices for each surjection and counts hits on each graph mask. They agree on the entire joint histogram of edge count and number of maps. The four earlier baseline counts also agree with the row dynamic program.

| Target | Accepting source graphs | Sum of labelled map counts | Positive map multiplicity (multiplicity: graphs) |
|---|---:|---:|---|
| F0001 | 1,037,730 | 1,042,830 | 1: 1,032,630; 2: 5,100 |
| F1001 | 770,137 | 1,635,030 | 2: 727,350; 4: 38,340; 6: 4,370; 8: 40; 10: 12; 12: 20; 14: 5 |

For independent ordered edges with probability theta, the exact existence probability is the sum of A_e theta^e (1-theta)^(25-e) over e. Here A_e already counts labelled relations. In increasing order of e from 0 to 25, the coefficients are

    F0001: 0,0,0,0,0,0,0,0,60,540,6440,35880,105780,191370,234120,207660,140040,73650,30260,9480,2130,300,20,0,0,0
    F1001: 0,0,0,0,0,0,0,0,0,0,0,2040,22400,80850,154850,187172,156785,96780,45940,17130,4965,1065,150,10,0,0

## A family with exponentially many maps to F0001

Five is the smallest source size admitting two distinct surjective bounded morphisms onto F0001. Surjectivity needs at least three points. For three and four points the total map count equals the number of successful frames. At five points the histogram above includes 5,100 examples with two maps.

More generally for each n>=3 some labelled n-vertex frame admits at least 2^floor((n-3)/2) distinct maps to F0001. Use target labels c,a,b with successor sets {c,a,b}, {c}, {c,b}, respectively. Begin with three source vertices 0,1,2 mapping to a,c,b with successor sets {1}, {0,1,2}, {1,2}. For each added pair u,v give u successors {1,v} and v successors {1,2,u}. There are two valid choices of their images. With (u,v) mapped to (a,c), their successor images are {c} and {c,b,a}. With both mapped to b, both successor images are {c,b}. The old rows are unchanged and each pair's choices involve only that pair and the fixed base. An extra vertex if needed has successor set {1} and maps to a. The base ensures surjectivity. Choices on different pairs therefore give the stated number of distinct maps on a single source graph. The target has trivial automorphism group since its three outdegrees differ. This is a worst-case multiplicity bound. The frequency of such frames under the random model is a separate question.

## Six labelled source vertices

There are 68,719,476,736 possible directed relations including loops. For a fixed three-point target F write X(R,F) for the number of labelled surjective bounded morphisms from the source R to F.

| Target | Sources with X>0 | Sum of X | Maximum X | Sources attaining the maximum |
|---|---:|---:|---:|---:|
| F0001 | 3,014,051,784 | 3,055,968,900 | 5 | 144 |
| F1001 | 2,632,571,224 | 5,726,448,900 | 30 | 6 |

The full positive multiplicity histograms, as pairs (maps, sources), are

    F0001: (1,2972653380), (2,40883580), (3,511080), (4,3600), (5,144)
    F1001: (2,2423138175), (4,190222155), (6,17768745), (8,1071600), (10,194208), (12,156730), (14,19440), (16,75), (24,60), (28,30), (30,6)

For edge probability theta the exact existence probability is the sum of A_e theta^e (1-theta)^(36-e). The coefficients A_e, in order e=0,...,36, are

    F0001: 0,0,0,0,0,0,0,0,0,120,1620,48000,618930,4202820,18995100,62106780,152371560,287986740,429458940,516206820,509333952,418905972,290998200,172731420,88482210,39384780,15253800,5104290,1449540,338880,62220,8340,720,30,0,0,0
    F1001: 0,0,0,0,0,0,0,0,0,0,0,0,0,50700,1818600,13669320,54147516,141402360,269326590,395974470,465525147,447833292,358000410,240377160,136666175,66252072,27560067,9885960,3058470,808500,178385,31500,4155,360,15,0,0

The computation in `experiments/six_vertex_counts.py` marks one successful map and groups marked maps by their ordered fibre sizes. All maps of the same profile are equivalent under permutation of source vertices. For one representative the row dynamic program counts compatible graphs, tracking the complete set of surviving maps and the edge-count polynomial. Multiplication by the multinomial number of marked maps of this profile restores labels. Summing over profiles counts a source with X=k precisely k times, so division by k recovers the source histogram. The script reproduces the five-point joint histogram by comparison with the direct graph generator. For six points it independently checks both the first and second factorial moments coefficient by coefficient by intersecting the row constraints of ordered map pairs.

### Exact maximum for F1001 at every source size

For every n>=3 the largest possible X(R,F1001) is exactly 2^(n-1)-2. Count maps with target labels c,a,b held fixed. For any successful map let A,B,C denote the respective fibres of a,b,c. Given A the rows with no successor in A are exactly B, by forth and back, and C is the remaining set. Hence A determines the whole map. All rows hit C, which is contained in the complement of A. Consequently no row misses that complement. If the complement could also serve as an a-fibre, its corresponding b-fibre would be empty, contradicting surjectivity. At most one subset in each complementary pair can serve as A. The pair consisting of the empty and the full set contributes none. Thus X<=2^(n-1)-1. Interchanging a and b acts freely on the maps, so X is even, giving X<=2^(n-1)-2.

For equality, take a looped hub joined both ways to all other vertices. Each other vertex has a loop and its only other outgoing edge goes to the hub. Send the hub to c and assign the other n-1 vertices to a,b with both labels used. Each leaf then sees its own label and c, and the hub sees all three labels. This gives 2^(n-1)-2 distinct maps and attains the upper bound.

At n=6 there are six labelled choices for the hub. These already account for every extremizer in the F1001 census. For F0001 at n=6 the extremizers comprise two isomorphism types. Join a hub both ways to all vertices of a bidirected loopless pentagon, with the hub loop optional. Each representative admits five maps, as checked by testing all surjections. The uniquely distinguished hub and the ten automorphisms of the pentagon give 6!/10 labelled copies per type, exhausting the 144 counted sources. The F0001 classification here concerns six vertices only.

## Seven labelled source vertices

The exact sample space contains 562,949,953,421,312 directed relations with loops. The joint histogram in `seven_vertex_histogram.csv` records one row per positive cell (target, edge count, labelled map count, number of source relations). Summing the last column over multiplicities at each edge count e gives the coefficient of theta^e (1-theta)^(49-e) for the existence probability.

| Target | Sources admitting a map | Sum of labelled map counts | Maximum maps on one source | Labelled maximizers |
|---|---:|---:|---:|---:|
| F0001 | 32,431,427,279,646 | 33,150,361,404,006 | 7 | 360 |
| F1001 | 32,053,972,278,205 | 71,214,991,878,366 | 62 | 7 |

The computation uses the marked-surjection census described above for six points. Direct intersections of row constraints for individual maps and pairs of distinct maps independently reproduce the first and second factorial moments for every edge count. Reproduce from the project root with `python experiments/seven_vertex_counts.py --csv experiments/results/seven_vertex_histogram.csv`.

### An upper bound for F0001 on arbitrary directed frames

For a labelled source R with n vertices, form the simple undirected graph H on the same vertices by joining distinct x,y when both arrows between x and y are absent from R. Let d be its clique number. For every surjection onto F0001 with fibres A,B,C of a,b,c, exactly the rows in C have a successor in A. Consequently A determines C and then B. All internal arrows of A are forbidden, including loops. Every b-vertex has neither an incoming nor an outgoing arrow across to A. Thus A is a nonempty loop-free clique of H that extends to a larger clique by adding any one vertex of B. Here loop-free means the vertices of A have no source self-loops. Counting these candidate sets gives an upper bound on labelled morphisms. In particular,

    X(R,F0001) <= sum_(j=1,...,d-1) binom(n,j).

If H has no triangles, every successful a-fibre is a singleton and X<=n. This bound is sharp at every n>=7. The next construction gives equality.

### Exact criterion for symmetric loopless complements

Suppose R is obtained from the simple complement G of a triangle-free simple graph H by putting both orientations on every edge and no loops. Each candidate a-fibre is {v}. Its forced b-fibre is the H-neighbourhood B of v, and its c-fibre C consists of the other vertices outside B and {v}. This candidate succeeds precisely when

1. B has at least two vertices and C is nonempty,
2. every vertex of C has a G-neighbour in C,
3. the G-edges between B and C meet every vertex on both sides.

Indeed the v-row already has exactly C as its successor set. The vertices of B form a clique in G by triangle-freeness of H, so their required hits within B are equivalent to |B|>=2. They have no arrows to v and must also reach C. Each vertex of C hits v and needs hits to both B and C. These are all the row conditions.

Take H to be a cycle of length n>=7. At every v the two H-neighbours are adjacent in G. Deleting them and v from H leaves a path on n-3>=4 vertices. Its simple complement has no isolated vertices, so every C-row hits C. Each B-vertex misses at most one C-vertex in G. No C-vertex can miss both B-vertices, since on a cycle of length at least seven their only common H-neighbour is v. Thus every singleton v supplies exactly one map. This proves X=n on the bidirected loopless complement of the cycle.

### All seven-point maximizers

The seven-cycle has 14 automorphisms (seven rotations and seven reflections). Complementation and replacing edges by both orientations preserve the automorphism group. Hence the cycle-complement example gives 7!/14=360 distinct labelled maximizers for F0001, exhausting the census. For F1001 the looped hub with six looped leaves gives 62 maps by the preceding general theorem. Its seven choices of hub exhaust the seven labelled maximizers.

The criterion for symmetric complements was checked against exact map semantics on every labelled triangle-free graph on three through six vertices. The directed extendible-clique bound was checked on every four-vertex directed relation with loops.

## Sharp leading term at every fixed missing-clique bound

On the vertices of R, form a simple graph H(R) by joining distinct u,v precisely when neither directed arrow u -> v nor v -> u is present. For a fixed integer d>=2, write M_d(n) for the maximum number of labelled surjective bounded morphisms from an n-point directed frame R onto F0001, subject to omega(H(R))<=d. Source loops are allowed. Then

    M_d(n) = d^(2-d) n^(d-1) + O_d(n^(d-2)).

Loopless symmetric sources already achieve the leading term. In particular M_3(n)=n^2/3+O(n), and M_4(n)=n^3/16+O(n^2). The earlier cycle construction gives the exact value M_2(n)=n for n>=7. When d=1 there are no maps. This is an extremum over sources with bounded missing-clique number. Its proof gives no estimate for the frequency of such sources in the random model. The lower construction and its use for this morphism count are internal hand mathematics. Priority and independent review are open.

### Upper bound

The successor sets of a,b,c in F0001 are {c}, {c,b}, {c,a,b} respectively. For any successful a-fibre A, the rows that hit A form precisely the c-fibre C, and the b-fibre B consists of the remaining vertices outside A. Thus A determines the entire map. There are no internal arrows in A and no arrows either way between A and B. Adding any vertex from the nonempty B extends A to a clique in H(R), so 1<=|A|<=d-1. Hence the sum of clique counts of sizes 1 through d-1 bounds X. For clarity we give the short extremal-graph argument. The classical comparison is due to Zykov; see Theorem 1 in David R. Wood, [On the maximum number of cliques in a graph](https://arxiv.org/pdf/math/0602191).

Initially give each source vertex weight one. Replace each clique's contribution by the product of its vertex weights, summing over the same sizes. If two positive-weight vertices are nonadjacent, the polynomial is separately linear in their weights and contains no term involving both. Move their combined weight to whichever has the larger linear coefficient, setting the other weight to zero. The polynomial cannot decrease. Repeating leaves positive weights supported on a clique of size at most d. Pad the list with zeros to length d. Now the polynomial is the sum of the elementary symmetric functions of degrees 1 through d-1 in these d weights. For two weights of fixed sum it is a constant plus a nonnegative multiple of their product. Balancing integer weights until they differ by at most one cannot decrease it. Thus the upper bound is the corresponding clique count in the balanced complete d-partite graph on n vertices. Its degree-(d-1) term is d*(n/d)^(d-1)+O_d(n^(d-2)), and all lower degrees total O_d(n^(d-2)).

### Source construction

First take n=d*m, with m sufficiently large for fixed d. Make d disjoint parts, each a loopless bidirected clique on the positions of the cyclic group Z/mZ. Put D=binom(d,2) and give each unordered pair of parts a distinct integer shift between 1 and D. For parts i<j with shift s, join position x in i to positions x and x+s in j, in both directions. No further edges are present. The graph of missing pairs is d-partite, so its clique number is at most d.

Choose an omitted part Q and an a-fibre A consisting of one point in each other part, with every pair of chosen positions at cyclic distance greater than g=3D. They are independent in the source: distinct chosen points are in different parts and each cross-edge has cyclic displacement at most D. Set C to the vertices having a successor in A, and B to the remaining vertices outside A. In a used part every point other than its chosen point belongs to C. In Q, the C vertices form the union of the two-element Q-neighbourhoods of the chosen points. All remaining Q vertices belong to B. For large m there are at least two vertices in B and at least two in C intersect Q.

We check the condition that is easy to lose in a nearly disconnected construction: every C-row in a used part must hit B. Let x be such a row, and consider its two neighbours in Q. Their cyclic distance is at most D. Each chosen point's Q-neighbourhood is within distance D of its own position. If x's two neighbours met two different chosen neighbourhoods, the corresponding chosen positions would be at distance at most 3D by the triangle inequality. So if both neighbours were in C, they would form exactly the neighbourhood of one chosen point. This too is impossible. The distance between the two endpoints identifies the shift for m>2D, hence identifies the source part relative to Q. Within a fixed source part the two-element neighbourhood identifies its position: two distinct translates of the pair could coincide only if twice its shift were zero modulo m. Therefore x would itself be the chosen point. This proves the required hit.

The other successor-image conditions follow directly. Every A-row hits C in its own part and has no edge to A or B. Every B-row hits B and C within Q and misses A. Every C-row hits A by definition and hits C within its own part since each relevant C portion has at least two vertices. The C-rows in Q hit B within Q, and the previous paragraph treats C-rows outside Q. All three fibres are nonempty.

### Counting and arbitrary n

Put t=d-1. For each omitted part there are m^t ordered position choices, since the used parts are distinguished. For any pair of slots at most (2g+1)*m^(t-1) choices violate the distance condition. Hence all but O_d(m^(t-1)) choices succeed. Distinct choices give different a-fibres. More explicitly, when m>=t*(g+1) and m>2D+2t+2, the number of separated choices per omitted part is

    m*(t-1)!*binom(m-t*g-1,t-1).

Fix the position of the first label, order the remaining labels around the circle, and split the circumference into t clockwise gaps of length at least g+1. This proves the formula, including t=1. Multiplying by d gives the claimed leading coefficient.

For n=d*m+h with 0<h<d, add h loopless vertices joined in both directions to all other vertices, including each other. They are isolated in the missing-pair graph. Extend every constructed map by sending these vertices to c. Each new row hits all three original fibres, and every former row already requires c as a successor. Thus the maps extend injectively and retain their leading count for all n. Combined with the upper bound this proves the claim.

### Finite checks

The script `experiments/bounded_clique_multiplicity.py` builds the actual source adjacency rows, reconstructs B and C from each candidate A, and checks every successor-image equality. It uses simultaneous cyclic translation to fix one position, with orbit size m for these distinguished-part choices. For d=3 and n=184 it found 9,760 successful two-point base transversals, including all 7,686 certified by separation. For d=4 and n=287 it found 813,376 successful three-point base transversals, including all 68,160 certified by separation. These two examples include one and three added universal vertices, respectively. The audit also covers n=22,87,89,284.

## Exact multiplicity for a reflexive star with r peripheral labels

Let T_r have labels c,1,...,r. Every vertex has a loop, c is joined both ways to each peripheral label, and there are no arrows between distinct peripheral labels. Write X_r(R) for the number of surjective bounded morphisms onto this labelled target from an n-point directed frame R with loops allowed. Let N(m,r)=r! S(m,r) be the number of onto colourings of m labelled vertices in r labelled colours, where S denotes a Stirling number of the second kind. The definition and recurrence for S are standard. [NIST DLMF §26.8](https://dlmf.nist.gov/26.8)

**Theorem.** For every r>=3 and every n>=r+1,

    max_R X_r(R) = N(n-1,r).

Equality holds precisely for a looped hub joined both ways to all other vertices, each other vertex having exactly its loop and an outgoing edge to the hub. Thus there are n labelled maximizers and one isomorphism type. For n<r+1 there is no surjection. For r=2 the preceding F1001 argument gives the same maximum, 2^(n-1)-2. The equality characterization below uses r>=3.

### Recovering the central fibre from one colour

For a successful map write C for the central fibre and A_i for the fibre of colour i. Every row in C or A_r hits A_r. No other row hits A_r. Knowing A_r therefore recovers C as the set of rows outside A_r that hit A_r. To encode the map, leave every peripheral vertex in its own colour and colour each central vertex arbitrarily with one of the first r-1 colours. The resulting r-colouring is onto. Its r-th colour class gives A_r, hence C. On the complement of C it gives all the remaining labels. The encodings of distinct maps are consequently disjoint.

### A source with a universal incoming column

Let h receive an arrow from every vertex, including itself. Every successful map sends h to c, since for any peripheral label some other peripheral label forbids an arrow to it. Omit h from the encoding and assign the other vertices of C arbitrary colours from 1,...,r-1. Decoding still works on the original known graph: h is known to be central and the entire fibre A_r is available in the colouring of the remaining n-1 vertices. Thus

    sum_(successful f) (r-1)^(|C_f|-1) <= N(n-1,r).

The stated hub and leaves attain the bound by taking every onto colouring of the leaves. If equality holds in the unweighted bound, then every successful map has C={h}, since r-1>1, and every onto colouring of the remaining vertices occurs. Any two distinct leaves can be given different colours, so there is no directed edge between distinct leaves. Every leaf must hit its own colour and hence must have a loop. Each leaf can be made the unique member of one colour, so the hub must have an arrow to each leaf. These conditions and the universal incoming column give exactly the asserted source.

### A source without a universal incoming column

In this case every central fibre has size at least two, because all rows must hit C. The encoding on all n vertices gives

    X_r(R) <= N(n,r)/(r-1)^2.

For n>=r+3 this is strictly less than N(n-1,r). To see this, put m=n-1. Count refinements of an (r-1)-block partition of m elements by splitting one block in two. A block of size b has 2^(b-1)-1 unordered nontrivial splits, at least b-1. Summing over blocks gives at least m-r+1 refinements. For m>=r+2 some partition contains a block of size at least three, so the total inequality is strict. On the other side every r-block partition admits exactly binom(r,2) merges. Consequently

    S(m,r-1)/S(m,r) < binom(r,2)/(m-r+1).

The Stirling recurrence gives N(n,r)/N(n-1,r)=r+S(m,r-1)/S(m,r). This is strictly below r+binom(r,2)/3, which is at most (r-1)^2 for r>=3. This proves the strict comparison.

For n=r+1 a successful map would have singleton centre, an impossibility in this case. For n=r+2 any successful map must have a two-element centre and r singleton peripheral classes. Two successful peripheral supports that share a vertex v have identical centres, since either centre is exactly the rows other than v hitting v. Thus distinct supports are disjoint. As r+2<2r there is at most one support, and it admits at most r! maps. The hub attains r!*binom(r+1,2), strictly more. This finishes the proof in every size range.

For fixed r>=3 the ratio of the no-universal-column upper bound to the optimum tends to r/(r-1)^2. Indeed N(m,r)/r^m tends to one by the union bound on missing colours. In particular a sequence of sources attaining an asymptotic fraction strictly above this ratio must eventually have a universal incoming column (assuming its liminf is strictly above the ratio). This is a deterministic statement about multiplicity, with no assumption on the distribution of the source. This theorem is an internal hand proof pending independent review and a priority check.

The exact census in reflexive_star_extremizers.py checks all six admissible pairs with 4 <= n <= 6 and r >= 3. It verifies the maximum, the edge count and the number of labelled maximizers. For n <= 5 it also checks the first two factorial moments by edge count independently.
