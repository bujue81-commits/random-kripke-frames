# Random Kripke Frames

[新账号交接与复现指南 · ML_as](docs/ML_AS_HANDOFF_ZH.md)

This branch studies surjective bounded-morphic images of random labelled Kripke frames. Its scope includes the fair-model classification of central targets through five vertices and selected Lean formalizations.

## Craig interpolation in the almost sure logic

**[Lean proves failure of Craig interpolation](RandomKripke/CraigDepth.lean)** for both the basic and universal languages. The two basic sides have depth two, use only three letters in total and share exactly one. An 18-point frame rules out every interpolant, including those using a universal modality. [The matching lower bound](RandomKripke/ShallowInterpolation.lean) proves that with a common letter and both basic sides of depth at most two, interpolation holds if either side has depth at most one. These results are independent of the handwritten probability classifications.

See [the proof and verification guide](paper/CRAIG_DEPTH.md), [Chinese explanation](docs/ALMOST_SURE_FMP_ZH.md) and [finite certificates](experiments/results/craig_depth.json). Run `python experiments/verify_craig_depth.py --replay`. The [depth one versus three example](RandomKripke/AsymmetricCraig.lean) is also unconditional. Its proof uses the first two moments of the number of independent sets with a marked member missing as a singleton trace. A [second proof](RandomKripke/MarkFivePositive.lean) establishes the five-point image premise itself, with probability at least 1/2048 for arbitrarily large sample sizes.

## Finite model property of the almost sure logic

**[A zero-one law for failures with small diamond operands](paper/LOG_OPERANDS.md)** holds for every fixed formula. Collect the truth sets of its local diamond operands up to a specified logarithmic cutoff. If a refuting valuation with their union below the threshold recurs, a fixed finite profile counterframe occurs as an image with probability tending to one. [Lean proves the equivalence](RandomKripke/ProfileSizes.lean) and a [sharp five-point example](RandomKripke/LogSharp.lean). The general FMP remains open.

The [finite profile criterion for local rules](RandomKripke/ProfileRules.lean) applies to any fixed number of letters. For three letters the [Python audit](experiments/profile_rules.py) finds 1,695 minimal allowed rules admitting profiles and 5,128 maximal rules without profiles. The [boundary lists](experiments/results/three_letter_profiles.txt) identify rules up to letter permutations. Run `python -X utf8 experiments/verify_log_operands.py` for Lean replay and finite checks.

[Lean now characterizes FMP by stabilization of valuations](paper/ALMOST_SURE_FMP.md#a-criterion-using-only-valuations-on-the-sample). Start with the letters true at each point and repeatedly split classes by the sets of successor classes. For each formula outside the almost sure logic, must some refuting valuation on its alphabet stabilize by a fixed round with positive upper limiting probability? This equivalence and the [exact order criterion](RandomKripke/Refinement.lean) are unconditional. The question remains open.

[Two disjoint reserves](paper/DISJOINT_RESERVES.md) removes the full-hit representative requirement in that case. The hand criterion accepts 368 of 3,456,000 supports with one mark row. [Minimum orders](paper/RESERVE_MINIMA.md) gives six proposed sharp orders, including two 43-point constructions. [Lean](RandomKripke/DisjointReserves.lean) proves the guarded FMP and decision equivalence under two probability hypotheses. Run `python -X utf8 experiments/verify_disjoint_reserves.py` to replay these results and the stabilization criteria, and check the [solver](experiments/disjoint_decision.py). A separate [hand proof for overlapping reserves](paper/OVERLAPPING_RESERVES.md) covers a partial row on the intersection with a full row on the second exclusive membership. Run `python experiments/overlapping_reserves.py` for its finite checks. All new asymptotic classification and minimum-order arguments await independent review.

The [partial internal hit criterion](paper/RESERVE_INTERNAL.md) lets the core, mark and reserve points miss some reserve attributes. Each present reserve membership must still have a full-hit representative. For two disjoint reserve attributes, 292 supports pass, including 10 with all internal hits full. [Lean](RandomKripke/ReserveInternal.lean) proves the guarded finite counterframe theorem and [presentation equivalence](RandomKripke/InternalDecision.lean) under two probability hypotheses. Their hand proofs await independent review. Run `python -X utf8 experiments/verify_reserve_internal.py` to replay the dependency chain and check the [solver](experiments/internal_decision.py) and finite targets. Unrestricted FMP remains open.

The [reserve membership criterion](paper/RESERVE_MASKS.md) treats any fixed number of additional tests under a core and mark guard. It permits overlap among the additional tests and arbitrary exterior hit patterns. Its two probability inputs are hand proofs awaiting independent review. [Lean](RandomKripke/ReserveDecision.lean) proves conditional finite presentation and [counterframe](RandomKripke/ReserveTransfer.lean) theorems. The [guarded solver](experiments/reserve_decision.py) checks a proposed failure by reevaluating it on its presentation. Run `python -X utf8 experiments/verify_reserve_masks.py` for the Lean replay and finite audits.

[Three disjoint tests with incomparable hit sets](paper/RESERVE_SUPPORT.md) give 16 choices of exterior rows. Lean proves the one-point cap and two mandatory hit patterns. The positive image constructions are hand proofs. A [separate hand argument](paper/RESERVE_ORDER.md) gives exact minimum counterframe orders for a family with three local tests, and triply exponential orders for a family with additional tests at basic modal depth three. These estimates await independent review. Run `python experiments/verify_reserve_support.py` to replay the necessary conditions and check the finite constructions and formulas.

The [odd-index construction](paper/PHASE_SEPARATION.md) gives a separate proposed proof with two letters per side. It yields an infinite family of pairwise incompatible requirements and explicit finite counterframes beginning at 5 and 50 vertices. [Lean](RandomKripke/PhaseSeparation.lean) proves unconditionally that disjoint-variable disjunctions cannot witness failure of Halldén completeness at basic modal depth two or less. The matching depth-three construction and its probability limits are hand proofs awaiting independent review. See the [formula and frame generator](experiments/phase_separation.py).

The [earlier disjoint-variable draft](paper/DISJOINT_WINDOWS.md) gives a proposed counterexample to Halldén completeness and Craig interpolation for the almost sure logic. It uses two formulas whose individual realization probabilities have positive limsup but whose simultaneous realization probability tends to zero. The basic modal formulas have depth three. The argument also applies with a universal modality. The probability separation is a hand proof. [Lean](RandomKripke/ThreeLevels.lean) checks the final interpolation argument under the stated premises. This leaves unrestricted FMP open.

The [three-level draft](paper/THREE_LEVELS.md) studies arbitrary finite test lists with nested hit sets $\varnothing,A,J$, subject to restrictions on memberships at the two lower levels. In one three-test example a pair of positive demands is feasible exactly when their sum is at most four. The [solver](experiments/three_levels.py) classifies 12,816 three-test supports within this guard. [Lean](RandomKripke/ThreeLevels.lean) verifies the guard, the conditional finite counterframe implication and the arithmetic of the example. The probability classification including the critical cases is a hand proof awaiting review.

The [three-pattern and simultaneous-hit draft](paper/JOINT_HITS.md) gives two extensions to arbitrarily many tests. [Lean](RandomKripke/ThreePatterns.lean) reduces assignments with at most three distinct memberships to two disjoint predicates. Separately, if every point hits all nonempty tests or none, a linear program gives a proposed criterion for arbitrary demands. For the row with no membership and no hits, the smallest number of nonempty tests giving a positive finite bound of $t$ is $2^t+1$ under this restriction. This last result is a hand proof. See the [finite audit and guarded solver](experiments/joint_hits.py).

The [two-test draft](paper/PAIR_CAPACITY.md) now covers arbitrary overlap, arbitrarily many letters and universal modalities. It proposes a finite counterframe theorem and [decision procedure](experiments/pair_capacity.py) for formulas with at most two distinct local diamond operands. Of the 65,535 nonempty exact supports, six have two incomparable sets of bounds. [Lean](RandomKripke/TestFragment.lean) proves that for every fixed test count the fragment's FMP is equivalent both to its atomic-test version and to the corresponding coloured transfer principle. The two-test probability argument is a hand proof awaiting independent review.

[Lean reduces the unrestricted problem](paper/DEPTH_THREE_REDUCTION.md) to basic formulas of depth exactly three of the form $\neg\Box\Box g$, where $g$ is a Boolean combination of atoms and diamonds of atoms. Equivalently, each such local rule realizable everywhere with probability of positive limsup must be realizable on a fixed positive image. The alphabet may grow.

[Lean also reduces FMP to one colouring](RandomKripke/PaletteReduction.lean) with an arbitrary fixed finite palette. Each pair of own colour and successor colour set on a positive image must occur on the sample. The [capacity draft](paper/PALETTE_CAPACITY.md) classifies all 4,095 nonempty exact supports for two disjoint tests with arbitrary fixed demands. It gives a [decision procedure](experiments/palette_capacity.py) for formulas with these two tests under a disjointness guard, allowing arbitrarily many letters. A fractional cover criterion applies to one family with any finite number of tests. The probability arguments are hand proofs. Lean verifies the guarded application conditional on the corresponding transfer principle.

The [colour recovery draft](paper/COLOUR_RECOVERY.md) treats any fixed finite number of colours. It proposes a first moment proof that with high probability no nonconstant colouring can be recovered from the sets of successor colours. This gives a necessary condition on finite images and a [Boolean decision procedure](experiments/guarded_systems.py) for closed guarded systems of arbitrary modal depth. Lean verifies the merging characterization and the logical consequences, with the probability estimate explicit as a hypothesis.

The [two-letter rule draft](paper/TWO_BIT_RULES.md) gives a proposed classification of all 65,536 Boolean rules on two letters and their two diamonds. It uses hand probability proofs and an exhaustive [boundary check](experiments/results/two_bit_rules.txt). Independent review of the asymptotic arguments is needed.

The [research note](paper/ALMOST_SURE_FMP.md) and [Chinese introduction](docs/ALMOST_SURE_FMP_ZH.md) give a common criterion in both languages. Lean verifies the existence of finite counterframes validating the entire almost sure logic for basic formulas of depth at most two and for formulas using a single distinct local diamond operand with arbitrary universal modalities. The general question remains open here. A [separate hand proof](paper/MARKED_KERNEL_IMAGES.md) studies ten- and twelve-point images for the oscillating MODAL-KERNEL formula.

The [independent-union draft](paper/INDEPENDENT_TESTS.md) gives a decision procedure and finite counterframes for any number of local tests when the formula requires their union to have no internal edges. Lean verifies the simultaneous copying criterion. The probabilistic proof is handwritten. The [one-letter, two-test reduction](paper/TWO_TEST_TABLES.md) and [completion draft](paper/TWO_TEST_COMPLETION.md) give a proposed decision procedure and a uniform 748-point counterframe bound in this fragment. The Lean proof assumes the probabilistic table principle. The hand estimates establishing that principle await independent review.

The [many-letter draft](paper/COLOUR_CAPACITY.md) treats two test sets comparable by inclusion or distinguished by a hit from outside their union. It describes multiplicity constraints and gives a guarded decision procedure. The [general constructions](paper/ROW_CONSTRUCTIONS.md) and [two-letter draft](paper/TWO_BIT_RULES.md) reduce the unresolved exact supports from 514 to [148 up to exchange](experiments/results/two_test_after_rules.txt). The recovery argument reduced this to [146](experiments/results/two_test_after_recovery.txt), and the disjoint-test stage left [43](experiments/results/two_test_after_palette.txt) with overlap. The [final list](experiments/results/pair_capacity.txt) records their proposed bounds.

```sh
python experiments/verify_joint_hits.py --replay
python experiments/verify_pair_capacity.py --replay
python experiments/verify_palette_capacity.py --replay
python experiments/verify_colour_recovery.py --replay
python experiments/verify_row_reduction.py --replay
python experiments/verify_colour_capacity.py --replay
python experiments/verify_as_fmp.py --replay
python experiments/verify_test_assignments.py --replay
python experiments/verify_two_test_tables.py --replay
```

## Characteristic formulas and Conjecture 4.5

The [six-page research draft](output/pdf/CHARACTERISTIC_GAP.pdf) ([source](paper/CHARACTERISTIC_GAP.tex)) gives a proposed counterexample to [Goranko's Conjecture 4.5](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=15). In both languages one countable frame validates the base and every proposed characteristic formula, yet refutes a fixed one-letter almost sure validity. The [countable proof](RandomKripke/CharacteristicGap.lean) and a separate [finite odd-cycle proof](RandomKripke/OddCycles.lean) are formalized in Lean for independent fair directed edges with loops.

The [finite-frame theorem](RandomKripke/FiniteProposal.lean) shows that the proposed logic and the almost sure logic have the same finite validating frames. The proposed logic therefore lacks the finite model property. This conclusion applies to any extension of the proposal that still omits an almost sure formula. See the [review guide](paper/CHARACTERISTIC_GAP_REVIEW.md) and [Chinese explanation](docs/CHARACTERISTIC_GAP_ZH.md). Independent review of the definitions and argument is welcome.

```sh
python experiments/verify_characteristic_gap.py --replay
```

## Uniform transfer from the countable frame

[How many modal tests expose a finite random frame?](paper/UNIFORM_TRANSFER.md) studies formulas valid on the countable random frame that fail on a finite sample. In the language with a universal modality, [Lean proves](RandomKripke/RectangleCover.lean) that the minimum number of distinct local tests equals the minimum number of empty rectangles whose supports cover the vertices. The note gives a hand proof of concentration on at most two adjacent integers in both languages for fixed edge probability. The [transition laws](paper/TRANSFER_WINDOW.md) give a proposed distribution inside the rounding window. Along selected sample sizes the basic language needs exactly one additional distinct test with high probability. The [arithmetic certificate](experiments/transfer_gap_certificate.py) checks an explicit finite example. See the [Chinese summary](docs/FAIR_FRAME_LIMITS_ZH.md) for the distinction between formalized steps and hand proofs.

## Relative non-finite axiomatizability

The [seven-page fair-model manuscript](output/pdf/CYCLE_EXTENSIONS.pdf) ([source](paper/CYCLE_EXTENSIONS.tex)) gives the argument checked in Lean and an exact comparison of theories generated by cycle formulas. Starting with lengths $T$, a finite supplement of almost-sure formulas can derive all consequences of lengths $S$ exactly when $S \setminus T$ is finite. One additional one-letter formula then suffices. In the universal language, the greatest missing length is the minimum possible common bound on the number of distinct local tests per added formula. The [formal comparison](RandomKripke/CycleExtensions.lean) restricts proofs to the chosen language throughout.

The [earlier eight-page research note](output/pdf/MISSING_EDGES.pdf) ([LaTeX source](paper/MISSING_EDGES.tex)) proposes a proof of [Goranko's Conjecture 4.8](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=17) in both languages. Pages 1–4 construct a one-variable formula missed by any given finite extension inside the almost sure logic. Page 5 derives an independent family and states simultaneous sharp bounds on modal depth and the number of distinct modal subformulas. Pages 6–8 prove the lower bounds.

In the fair model, [Lean proves relative non-finite axiomatizability](RandomKripke/FairSeparation.lean) in both languages with no remaining probability assumptions. [The stronger hierarchy theorem](RandomKripke/TestHierarchy.lean) allows infinitely many generators with a common bound on the number of distinct local tests per generator. In the universal language every increase of that bound gives a strictly stronger logic, and their union is the almost-sure logic. The [formal proof guide](paper/FAIR_SEPARATION.md) and [Chinese introduction](docs/FAIR_SEPARATION_ZH.md) explain the two estimates used by Lean. The full biased extension and sharp depth bounds remain hand proofs. Independent review is welcome. See the [review instructions](paper/MISSING_EDGES_REVIEW.md), [Chinese overview](docs/MARKED_CYCLES_REVIEW_ZH.md) and [earlier characteristic-formula proof](paper/NONFINITE_AXIOMATIZABILITY.md).

```sh
python experiments/verify_missing_edges.py
```

## Review copy v0.3

- [English paper with six proof appendices (PDF)](paper/SMALL_CENTRAL.pdf)
- [Review bundle with source, CSV and Python checks (ZIP)](paper/Small-Central-Review-v0.3.zip) and [review instructions](paper/REVIEW_COPY.md)
- [Five-point classification table](experiments/results/five_point_fair.csv) and [proof index in Chinese](paper/FIVE_POINT_CENSUS_ZH.md)
- [Literature notes](docs/FIVE_POINT_LITERATURE_ZH.md) and [earlier work](docs/RELATED_WORK.md)

The draft reports 2,966 zero limits, 74 one limits and four nonconvergent probabilities among 3,044 five-point central targets. Finite checks reproduce the census. The asymptotic proofs await independent review and are not covered by the Lean checks.

From the repository root, run the following with Python 3.11 or later and assertions enabled.

```sh
python experiments/standalone_referee.py
python experiments/integrated_census.py
python experiments/final_five_audit.py
```

## Beyond the review copy

The [initial sieve](paper/SIX_POINT_OBSTRUCTIONS_ZH.md) leaves 594 of 291,968 six-point central targets in the fair model. The subsequent drafts classify 260 more. The current totals are **291,076 zero limits, 528 one limits, 30 oscillating cases and 334 open cases**. These asymptotic arguments await independent review.

| Working note | New zero | New one | New oscillating | Remaining |
|---|---:|---:|---:|---:|
| [Splitting a five-point target](paper/SIX_POINT_SPLITS_ZH.md) | 34 | 0 | 24 | 536 |
| [Replicating centres](paper/SIX_POINT_CENTRES_ZH.md) | 0 | 19 | 0 | 517 |
| [Two restricted columns](paper/SIX_POINT_TWO_COLUMNS_ZH.md) | 0 | 12 | 0 | 505 |
| [A marked row and a third column](paper/SIX_POINT_MARKED_THIRD_ZH.md) | 0 | 14 | 0 | 491 |
| [A family of 32 targets](paper/SIX_POINT_CHAIN_ZH.md) | 27 | 2 | 0 | 462 |
| [Adding the edge from D to B](paper/SIX_POINT_FORK_ZH.md) | 17 | 11 | 0 | 434 |
| [D misses both A and B](paper/SIX_POINT_JOINT_MISS_ZH.md) | 32 | 12 | 0 | 390 |
| [D misses A, B and every auxiliary label](paper/SIX_POINT_TRIPLE_MISS_ZH.md) | 22 | 2 | 0 | 366 |
| [B and C miss each other](paper/SIX_POINT_MUTUAL_ZH.md) | 24 | 2 | 6 | 334 |

For six of the oscillating targets, the [mutual-miss draft](paper/SIX_POINT_MUTUAL_ZH.md) derives a subsequential limit set of approximately **[0, 0.0859633]**. The [numerical checks](experiments/results/six_point_mutual_means.csv) evaluate witness expectations. The argument converting these means to probabilities is in Section 4.

See the [minimal targets through order five](experiments/results/minimal_zero_through_five.csv), [follow-up table for all 594 targets](experiments/results/six_point_followup.csv) and [remaining codes](experiments/results/six_point_after_mutual.txt). With NumPy installed, run `python experiments/six_point_audit.py` to rebuild the tables and check the successive partitions.

### Marked cycles

The [marked-cycle research draft](paper/MARKED_CYCLES_ZH.md) extends one six-point example to a family with k marked vertices and a missing cycle of length r. Its proposed classification gives a zero limit for r > 2k, a full interval of subsequential limits for r < 2k, and bounded oscillation at r = 2k. For rigid markers the critical peaks decrease strictly to zero.

Run `python experiments/marked_cycles.py` to check the finite counts and reproduce the [peak table](experiments/results/marked_cycle_peaks.csv). The [first three profiles](paper/marked_cycle_peaks.png) are drawn by `python experiments/plot_marked_cycles.py` with Matplotlib. The asymptotic arguments await independent review.

The [mapping count draft](paper/MARKED_CYCLE_COUNTS_ZH.md) derives a joint Poisson approximation for mapping orbits and a [parameter correction](experiments/results/marked_cycle_count_shift.csv). The [quotient draft](paper/MARKED_CYCLE_QUOTIENTS_ZH.md) argues that every proper image occurs with probability tending to one. Run `python experiments/marked_cycle_count_audit.py` and `python experiments/marked_cycle_quotients.py` for exact finite checks and the [quotient table](experiments/results/marked_cycle_quotients.csv).

## Probability model

For each n, let

\[
G_n=([n],R_n),\qquad \Pr(xR_ny)=1/2
\]

independently for every ordered pair (x,y), including loops. The sample space is labelled.

For a fixed finite frame F, write

\[
p_n(F)=\Pr(G_n\twoheadrightarrow F),
\]

where the arrow denotes a surjective bounded morphism. Under the Jankov–Fine characteristic-formula correspondence,

\[
\mu_n(\chi_F)=1-p_n(F).
\]

## Current research target

Three-point central frames with vertex order (c,a,b):

\[
F_{0001}=\begin{pmatrix}1&1&1\\1&0&0\\1&0&1\end{pmatrix},
\qquad
F_{1001}=\begin{pmatrix}1&1&1\\1&1&0\\1&0&1\end{pmatrix}.
\]

The repository contains:
- Lean 4 definitions and finite theorems for frames and bounded morphisms (`RandomKripke/FiniteFrames.lean`);
- Lean equivalence between F1001 bounded morphisms and fibrewise partition conditions (`RandomKripke/F1001Characterization.lean`);
- Lean implication from an F0001 bounded morphism to the weaker witness event used in its first-moment estimate (`RandomKripke/F0001Witness.lean`);
- a finite Lean counterexample to the eta-preservation step in Goranko (2020), Proposition 4.7 (`RandomKripke/GorankoEtaCounterexample.lean`);
- a hand first-moment proof for the chain frames F_r, r≥2 (`proofs/GORANKO_CHAIN_FRAMES_FIRST_MOMENT.md`);
- Lean exact n=3 labelled source-frame counts (`RandomKripke/ExactSmallN.lean`);
- exact Python quotient audits;
- exact small-n random-frame enumeration;
- hand-proof drafts for the first-moment estimates;
- an audit of proper bounded-morphic images and minimality.

## Build and reproduce

```bash
lake exe cache get
lake build
python3 experiments/finite_quotient_audit.py
python3 experiments/exact_random_frames.py
python3 experiments/expected_partition_sum.py
python3 experiments/goranko_chain_first_moment.py
# Optional larger-n audit (requires: pip install numpy scipy)
python3 experiments/large_n_audit_numpy.py
```

The CI workflow runs all three Python audits, the standard `lake build`, and explicit builds of `RandomKripke.ExactSmallN`, `RandomKripke.F1001Characterization`, `RandomKripke.F0001Witness`, and `RandomKripke.GorankoEtaCounterexample`.

## Current hand-proof bounds

The current asymptotic proof drafts claim

\[
\Pr(G_n\twoheadrightarrow F_{0001})=O(1/\sqrt{\ln n}),\qquad
\Pr(G_n\twoheadrightarrow F_{1001})=O(1/\ln n).
\]

These are hand proofs, not Lean-verified probability theorems or externally refereed results. The Goranko chain-family estimate is also a hand proof: for each fixed r≥2 it claims exp(-Ω_r((ln m)^2)).

## Research discipline

- Distinguish proved results, conjectures, and open proof obligations.
- Do not infer asymptotic results from finite computations.
- Lean-checked finite theorems are distinct from hand-written asymptotic probability proofs.
- No `sorry` is used in completed Lean declarations.
- Bibliographic novelty remains to be checked against primary sources.

## Project notes

- [Theory background: Goranko's framework and minimality](docs/THEORY_BACKGROUND.md)
- [Related work and novelty audit](docs/RELATED_WORK.md)
- [Research status](docs/RESEARCH_STATUS.md)
- [Proof audit](docs/PROOF_AUDIT.md)
- [Independent F0001/F1001 proof audit](proofs/INDEPENDENT_PROOF_AUDIT_2026-11-25.md)
- [Goranko Proposition 4.7 eta-preservation counterexample](proofs/GORANKO_2020_PROP_4_7_ETA_COUNTEREXAMPLE.md)
- [F0001 first-moment proof](proofs/F0001_first_moment.md)
- [F1001 first-moment proof](proofs/F1001_first_moment.md)
- [Proper images and minimality](proofs/proper_images_and_minimality.md)
- [Exact small-n counts](experiments/results/exact_small_n.md)
- [Bibliography](references.bib)
