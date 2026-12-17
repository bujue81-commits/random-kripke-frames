# Random Kripke Frames

This branch studies surjective bounded-morphic images of random labelled Kripke frames. Its scope includes the fair-model classification of central targets through five vertices and selected Lean formalizations.

## Uniform transfer from the countable frame

[How many modal tests expose a finite random frame?](paper/UNIFORM_TRANSFER.md) studies formulas valid on the countable random frame that fail on a finite sample. In the language with a universal modality, [Lean proves](RandomKripke/RectangleCover.lean) that the minimum number of distinct local tests equals the minimum number of empty rectangles whose supports cover the vertices. The note gives a hand proof of concentration on at most two adjacent integers in both languages for fixed edge probability. The [transition laws](paper/TRANSFER_WINDOW.md) give a proposed distribution inside the rounding window. Along selected sample sizes the basic language needs exactly one additional distinct test with high probability. The [arithmetic certificate](experiments/transfer_gap_certificate.py) checks an explicit finite example. See the [Chinese summary](docs/FAIR_FRAME_LIMITS_ZH.md) for the distinction between formalized steps and hand proofs.

## Relative non-finite axiomatizability

The [eight-page research note](output/pdf/MISSING_EDGES.pdf) ([LaTeX source](paper/MISSING_EDGES.tex)) proposes a proof of [Goranko's Conjecture 4.8](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=17) in both languages. Pages 1–4 construct a one-variable formula missed by any given finite extension inside the almost sure logic. Page 5 derives an independent family and states simultaneous sharp bounds on modal depth and the number of distinct modal subformulas. Pages 6–8 prove the lower bounds.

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
