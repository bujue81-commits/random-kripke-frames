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
