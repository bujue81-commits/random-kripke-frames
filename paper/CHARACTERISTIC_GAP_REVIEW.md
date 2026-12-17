# Review guide for the characteristic-formula counterexample

Start with the [five-page note](../output/pdf/CHARACTERISTIC_GAP.pdf), its [LaTeX source](CHARACTERISTIC_GAP.tex) or the [Chinese introduction](../docs/CHARACTERISTIC_GAP_ZH.md). The manuscript is a draft for independent review. No priority or external refereeing is claimed.

## Exact question and conventions

Compare the formalization with Goranko (2020), [Definition 2.2 and Lemma 2.3](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=6), [the double-box translation](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=11) and [Conjecture 4.5 with Proposition 4.6](https://www.aiml.net/volumes/volume13/Goranko.pdf#page=15).

* Validity quantifies over all points and valuations. The sample space in [CycleSeparator](../RandomKripke/CycleSeparator.lean) consists of all labelled adjacency matrices, one independent fair bit for every ordered pair including the diagonal. The limit requires the failure fraction eventually below each positive reciprocal.
* [InvisibleEdge](../RandomKripke/InvisibleEdge.lean) defines the successor-image equality for a surjective bounded morphism and proves validity transfer. [ExplicitFrame](../RandomKripke/ExplicitFrame.lean) realizes both directions of every one-point extension and its loop on the natural numbers. The general theorem works for any such countable presentation.
* [CharacteristicGap](../RandomKripke/CharacteristicGap.lean) expands the diagram into an occurrence clause for every label, totality and uniqueness at each point, and exact hits or misses for each ordered label pair. The switch selects the primitive universal box or the double local box for **all** global clauses, including existence. Finite targets use labels numbered from zero. Renaming variables has no effect under uniform substitution.
* The basic-language countermodel even allows every universal-language base validity as a premise and the larger set of rules. The theorem `conjecture_45_counterexample` also states the result with every step restricted to the chosen language by [DerivesIn](../RandomKripke/CycleExtensions.lean). The proof admits the entire infinite family at once. There is no bound on proofs or substitutions.

## Inspection order

| Declaration | What to scrutinize |
|---|---|
| [fork_one_letter, fork_to_blocks and fork_almost_sure](../RandomKripke/ForkFormula.lean) | The sets are defined by one valuation. In particular a vertex outside all three sets must see both the first and second sets. |
| [three_block_rate and fair_no_blocks](../RandomKripke/ThreeBlocks.lean) | The three upper bounds count a large edgeless square, two disjoint sets forcing three empty blocks, and a small set hit from almost every row. The exceptional rows need not avoid the columns. All inequalities are integer counts. |
| [scheduled_image](../RandomKripke/CountableImages.lean) and [enumerated_centre_image](../RandomKripke/ForkImages.lean) | One source-label request per step, every request is served, all skipped vertices receive the centre label. No finite-size assumption remains in this part. |
| [fork_refutes](../RandomKripke/ForkFormula.lean) | The triangle and infinite ray with the special fork have the indicated truth sets. Both choices of the global operator give failure. |
| [ray_repeats, short_fork_image, complete_fork_image](../RandomKripke/ForkImages.lean) | Finiteness of an arbitrary target forces collisions, cancellation is valid even when a label is the centre, and the odd triangle rules out alternation. |
| [characteristic_iff and characteristic_gap](../RandomKripke/CharacteristicGap.lean) | Recover the surjective bounded morphism in both directions. The same countable frame validates every proposed generator and refutes the fixed formula. |
| [finite_central_consequence and finite_witness_gap](../RandomKripke/CharacteristicGap.lean) | Finite centred consequence still holds. The countermodel also defeats the larger family of almost sure formulas whose counterexamples on two-step universal frames always descend to finite images. |

The proof uses the length-one case of [repairs_frequent](../RandomKripke/FairSeparation.lean) to validate almost sure formulas on both possible finite images. The manuscript instead gives a direct balanced-partition proof. The last page offers a separate finite-cycle argument for underivability. That argument and the fixed-bias calculation are hand proofs. This result does not decide the existence of a different recursive basis or the Kripke completeness of the almost sure logic.

## Reproduction

Use the pinned Lean 4.36.0 toolchain and Python 3.11 or later. Run from the repository or extracted bundle root.

~~~sh
python experiments/verify_characteristic_gap.py --replay
~~~

The [runner](../experiments/verify_characteristic_gap.py) discovers the 27 local modules imported by the final result, including the entry module, rebuilds them from source, checks four signatures and the axiom reports of 350 theorem declarations, and runs the [finite audit](../experiments/fork_frame_audit.py). Its [shared build helper](../experiments/verify_missing_edges.py) uses the standard libraries only. The extra replay asks Lean's own kernel to recheck declarations in a fresh environment. It can be omitted. This checks the encoded claims, leaving interpretation against the original question for reviewers.

The finite audit exhausts all labelled relations and one-letter valuations through four vertices. It checks the two formula versions agree on all 6,003 four-point two-step universal frames. It enumerates 142,414 partitions of centred cycles of lengths two through nine, and checks the proposed valuations on 49 odd cycles and 100 ray truncations. A finite truncation need not have the same quotients as the countable frame.

To rebuild the paper with Tectonic run `tectonic --outdir output/pdf paper/CHARACTERISTIC_GAP.tex`. The figure is included. Only regenerating the [vector diagram](fork_figure.py) requires ReportLab.
