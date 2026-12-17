# A Lean proof of relative non-finite axiomatizability in the fair model

The question is [Goranko (2020), Conjecture 4.8, p. 265](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=17). Given every validity of the countable random frame, can a finite list of additional axioms generate all almost-sure finite-frame validities by normal modal rules? The formal answer is **no**, in the basic language and in its extension by the universal modality. One propositional letter suffices to exhibit an omitted formula.

This note describes the formal argument for independent fair directed edges, loops included. It also gives a strict hierarchy of possibly infinite sets of generators. The [seven-page paper](../output/pdf/CYCLE_EXTENSIONS.pdf) presents this argument and the extension theorem below. The [earlier manuscript](../output/pdf/MISSING_EDGES.pdf) uses a different probability argument covering every fixed edge probability in $(0,1)$. Those additional probabilities and the sharp depth results there remain hand proofs. The correspondence between the formal definitions and the literature is open to independent review.

## Statements to inspect first

| Lean declaration | Conclusion |
|---|---|
| [no_bit_frame_basis_in](../RandomKripke/CycleExtensions.lean) | A direct statement with all formulas, proof lines, substitutions and rules confined to the chosen language. |
| [finite_cover_iff and optimal_supplement_iff](../RandomKripke/CycleExtensions.lean) | Finite supplements are characterized by inclusion up to finitely many lengths. A single one-letter formula can attain the optimal local test bound in the universal language. |
| [explicit_fair_separation](../RandomKripke/FairSeparation.lean) | Given any finite list of almost-sure validities, a one-letter almost-sure validity is underivable over the base and the list. |
| [extension_no_finite_basis and no_finite_normal_basis](../RandomKripke/FairSeparation.lean) | The negation of a finite relative basis for any countable frame with the extension property, and unconditionally for the explicit bit frame. |
| [test_logic_gap](../RandomKripke/TestHierarchy.lean) | Even all almost-sure axioms with fewer than $m$ distinct local tests together miss the length-$m$ separator in either language. |
| [universal_test_threshold and test_logic_union](../RandomKripke/TestHierarchy.lean) | For the universal language the exact generator threshold is $m$. The levels strictly increase from zero and exhaust the almost-sure logic. |
| [intermediate_order and intermediate_interval](../RandomKripke/MissedCycleLogics.lean) | Selecting lengths $k+2$ embeds the inclusion order on subsets of the natural numbers into the interval from base to almost-sure logic. |

## Matching the definitions

* In [CycleSeparator](../RandomKripke/CycleSeparator.lean), `fairRows` reads bit $xn+y$ of a word below $2^{n^2}$ for the ordered pair $(x,y)$. Thus every labelled relation has one word. For each positive integer $k$, `fairLimit` requires $k$ times the number of failures to be strictly below the total number of words for all sufficiently large $n$. This expresses convergence of the failure probability to zero. It does not require a zero-one law for other events.
* [CountableImages](../RandomKripke/CountableImages.lean) prescribes both directions to a finite initial segment and the new loop independently, with a fresh witness outside that segment. Every finite set is contained in such a segment and unspecified bits can be filled arbitrarily. This gives the usual extension property on a countably enumerated domain. [ExplicitFrame](../RandomKripke/ExplicitFrame.lean) proves it for a concrete relation on the natural numbers. The general theorem applies directly to any enumeration satisfying the property. No probability measure on infinite graphs is needed in Lean.
* In [InvisibleEdge](../RandomKripke/InvisibleEdge.lean), validity quantifies over **all** valuations and vertices. The syntax uses negation, conjunction, local diamond and universal box. Implication and local box are abbreviations. `Derives` permits modus ponens, uniform substitution, and local and universal necessitation. Every validity of the chosen countable frame is available, including all frame-independent validities. `sound` proves that validity on a single counterframe is closed under those rules.
* The Boolean switch selects the language of the separator. For the basic case, `inFragment false` excludes the universal operator. Even then we allow all base validities in the larger language and all its rules during derivation. A basic derivation would in particular be a derivation with these permissions. The list in `explicit_fair_separation` may itself contain universal operators. Its only hypothesis is almost-sure validity of each entry, necessary for any sound basis. The closed theorem `no_finite_normal_basis` quantifies over all candidate lists.

## Why a cycle works

Let $D_m$ have a centre and $m$ peripheral points, with every ordered pair present except $i$ to its successor modulo $m$. A repair fills the column of a peripheral point, restoring exactly one edge. A surjective bounded morphism onto a target requires the successor labels of every source point to be **exactly** the successors of its label. This is `mapsOnto`. Validity passes to the target by `image_valid`. The centre ensures the countable base maps onto $D_m$.

For a set $S$, let $N(S)$ consist of the rows with no hit in $S$. The one-letter formula starts at the last peripheral point and repeatedly uses negated diamond to name preceding points. It forbids the resulting names from all being seen at a root while satisfying disjointness and the cyclic equations $A_i=N(A_{i+1})$ everywhere. In the basic language a double box enforces the equations when all points are reachable in two steps, an event of probability tending to one by [FairTwoSteps](../RandomKripke/FairTwoSteps.lean). Singleton names give a countervaluation at the centre of $D_m$.

### Excluding all cycle lengths simultaneously

For $|S|=a$ and $|T|=b$, the probability of $N(S)=T$ is $2^{-ab}(1-2^{-a})^{n-b}$. [MissedColumns](../RandomKripke/MissedColumns.lean) proves the corresponding integer count in the presence of an event untouched by these columns. For a disjoint tuple of sets the equations use disjoint columns, so their probabilities multiply. This also handles the two opposite rectangles for $m=2$ and the single block for $m=1$.

For each size profile, bound the number of disjoint tuples by the product of the individual binomial coefficients. We drop disjointness **only in the count of choices**, after bounding the probability for disjoint tuples. Absorb the coefficient at the arriving size into the transition

$$
K(a,b)=\binom nb 2^{-ab}(1-2^{-a})^{n-b}.
$$

Take an integer $D\ge1$ and choose $t$ with $t2^t\le n<(t+1)2^{t+1}$. If $t\ge 4D^2+2D$, [CycleEnvelope](../RandomKripke/CycleEnvelope.lean) proves, for positive $a,b$,

$$
D\,2^{|a-t|} K(a,b) \le 8(1+|b-t|)^2.
$$

The key estimate in [MissedBinomial](../RandomKripke/MissedBinomial.lean) uses $M_n(k)=\binom nk r^{n-k}$, with $r=2^a-1$. For $k\ge4D^2+D$, adding $D$ neighbouring terms in the appropriate direction yields $D M_n(k)\le2(r+1)^n$. For small $k$ the distance from $t$ absorbs the loss. The relation $(k+1)M_{n+1}(k+1)=(n+1)M_n(k)$ allows shifts in either direction according to the sign of $a-t$.

In a cyclic product every size occurs once as departure and once as arrival. The sum of $(1+|b-t|)^2 2^{-|b-t|}$ over the available sizes is at most 24 by telescoping. [CycleUnion](../RandomKripke/CycleUnion.lean) and [MissedCycleLimit](../RandomKripke/MissedCycleLimit.lean) therefore give

$$
\Pr(\text{a disjoint missed cycle of length }m)\le (192/D)^m.
$$

Only lengths up to $n$ are possible. Taking $D=192(k+1)$ and summing the finite geometric series gives a probability strictly below $1/k$ for the union over **all** positive lengths. Consequently `fair_cycle_family` validates all the separators in both languages on a single event of probability tending to one.

### Why the repair estimate suffices

Suppose a formula fails on a particular repair. Every source mapping onto that repair also fails it. To contradict almost-sure validity it suffices to find arbitrarily large sizes for which the image probability is at least $1/4$. This is exactly the use of the reciprocal $k=4$ in [frequent_repair_valid](../RandomKripke/RepairMoments.lean).

Fix $m\ge1$ and the repaired column. For each integer $s\ge\max(4,6m^2,4(m+1))$ set

$$
a=3ms,\quad H=3(m-1)s,\quad b=2^{H+s},\quad n=2^{H+2s}.
$$

Give each peripheral label $a$ slots, each with a separate pool of $b$ candidates. Reserve $a$ further points for the centre. The inequalities $mab+a\le n$, $2ma\,2^H\le b$ and $4n(m+1)\le2^a$ are verified in [repairs_quarter](../RandomKripke/FairSeparation.lean). Choose one candidate per slot and send every unused point to the centre. There are $L=b^{ma}$ selections.

1. **Partial selection.** The remaining forbidden pairs form a directed path of rectangular blocks. All $M=(m-1)a^2$ designated edges must be absent. This event has probability $2^{-M}$.
2. **Pair overlap.** For a pair of selections let $k_i$ count the agreements in label $i$. Shared forbidden pairs number $J=\sum_{i\to j} k_i k_j$ along the path. [RepairOverlap](../RandomKripke/RepairOverlap.lean) proves $mJ\le(m-1)a\sum_i k_i$. On an edge from rank $r$ to rank $r+1$, use $k_i k_j\le a k_i$ for $m-1-r$ copies and $k_i k_j\le a k_j$ for $r+1$ copies. Every vertex receives total coefficient $m-1$.
3. **Second moment.** The joint partial probability divided by $2^{-2M}$ is $2^J\le (2^H)^{\sum k_i}$. For a fixed first selection, summing these weights over second selections costs at most $(b+2^H)^{ma}\le2L$ by [RepairSelections](../RandomKripke/RepairSelections.lean) and [RepairEdges](../RandomKripke/RepairEdges.lean).
4. **Completion.** Each required row and target label has $a$ bits untouched by the partial event, using the reserves for the centre. A union bound over at most $n(m+1)$ demands gives conditional failure probability at most $1/4$. [RepairCompletion](../RandomKripke/RepairCompletion.lean) checks the resulting map including all rows sent to the centre.
5. **Conclusion.** Let $Z$ be $2^M$ times the number of complete selections. Then $\mathbb E Z\ge3L/4$ and $\mathbb E Z^2\le2L^2$. If $I$ indicates existence of an image, $4LZ\le Z^2+4L^2 I$ pointwise. Taking expectations proves $\Pr(I=1)\ge1/4$. All formal inequalities are integer counts after clearing denominators.

This establishes the input needed for separation without proving convergence to one of the repaired-image probability asserted in the manuscript.

## From transfer to a strict hierarchy

Fix a countervaluation on $D_m$. For each distinct local diamond operand having a witness, mark one witness. With fewer than $m$ tests there is an unmarked peripheral column. Restoring its missing edge preserves every subformula at every vertex. Indeed if the new edge could supply a previously absent witness, the marked witness for that same operand was already accessible, since a row misses at most one point. This contradiction applies separately to each formula and valuation. No common choice of edge is required.

Hence $D_m$ validates **every** almost-sure generator with fewer than $m$ tests. Validity on $D_m$ also protects against arbitrary substitutions and derivations. For a finite list, choosing $m$ above its total number of diamond occurrences suffices, giving the direct proof in [FairSeparation](../RandomKripke/FairSeparation.lean).

For the stronger version, [TestHierarchy](../RandomKripke/TestHierarchy.lean) lets $L_d$ be generated by the full base and all almost-sure formulas with at most $d$ distinct local diamond operands. Repetitions count once. The bound is on the generators only. The universal separator uses just the $m$ successive names as operands. Thus for every $m\ge1$,

$$
\psi_m^U\in L_d \quad\Longleftrightarrow\quad m\le d.
$$

This gives $L_d\subsetneq L_{d+1}$ for every $d\ge0$. Their union is the entire almost-sure universal logic by `test_logic_union`. The basic separator also witnesses non-generation for $d<m$, even with the larger language allowed in the proof. The exact threshold above counts **local tests only**. The manuscript's Theorem 6 counts all distinct modal subformulas, including the universal box.

## Comparing two sets of generators

In [CycleExtensions](../RandomKripke/CycleExtensions.lean), `DerivesIn` checks the language of each initial formula and each substituted formula, and permits universal necessitation only for the extended language. `proof_in_fragment` shows every derived formula stays in that language. `forget_fragment` embeds this proof system into the stronger one used in the original separation. The closed result `no_bit_frame_basis_in` rules out equality between the logic of almost-sure validities and the normal extension by any finite list in that language.

Here index $i$ names length $i+1$, so the missing loop at length one is included. Write $C(S)$ for `cycleTheory` with selected **lengths** $S$. Given a source $C(T)$ and a target $C(S)$, the question is whether the augmented source contains the target. This direction matters. If $T$ is a subset of $S$ the construction below also gives equality.

* `omitted_cycle_model` and `theory_order` give the counterframe for each omitted length and the inclusion criterion without supplements.
* `finite_cover_iff` and `bounded_cover_iff_finite` characterize two kinds of help, a finite list or an arbitrary set with a uniform test bound. Either works precisely when $S\setminus T$ is finite. The obstruction applies to arbitrary almost-sure formulas, including ones with many variables.
* `single_formula_iff` takes the conjunction of the missing generators on the same letter. It is a theorem of the target. `universal_cover_iff` and `optimal_supplement_iff` prove the exact threshold for the extended language, since all conjuncts share the same list of local operands. The empty difference has cost zero and an infinite difference admits no common finite bound.

The [finite comparison audit](../experiments/cycle_extension_audit.py) checks 8,192 ordered pairs across both languages, using every subset of lengths one through six. It evaluates the actual one-letter generators on their counterframes and counts shared operands. The lower bound for unrestricted supplemental formulas comes from the proof.

## Reproduction and review

Run `python experiments/verify_missing_edges.py --replay` with the pinned Lean version and Python 3.11 or later. The [runner](../experiments/verify_missing_edges.py) rebuilds in a temporary directory, checks the public signatures and theorem dependencies, and asks Lean's own kernel to replay the cycle extension module and its imports from a fresh environment. Omit `--replay` to skip this extra pass. The [finite counting audit](../experiments/cycle_estimate_audit.py) independently enumerates relations through four points and checks path overlaps and parameter inequalities on small examples.

The kernel checks the stated definitions and proofs. Reviewers should check the interpretation of normal closure and the countable extension property against the original question. No conclusion about recursive axiomatizability, completeness of a proposed infinite basis, or priority is assumed.
