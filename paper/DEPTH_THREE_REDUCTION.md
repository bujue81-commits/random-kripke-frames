# Depth three and one local rule

The question is the finite model property (FMP) of the almost sure logic itself. It remains open here. This note gives equivalences verified in Lean, without any hypotheses about the new asymptotic constructions. The [two-letter application](TWO_BIT_RULES.md) uses additional hand proofs.

## Statement

Use the [fair frame model and definitions](ALMOST_SURE_FMP.md). Each ordered pair, including a loop, is a separate fair bit. A formula is almost surely valid if the probability of validity at all points under all valuations tends to one. A finite counterframe must validate the **entire** almost sure logic in the language being studied. A positive image is one fixed finite frame $D$ with
$$
\limsup_n\Pr(G_n\twoheadrightarrow D)>0
$$
for surjective bounded morphisms. All witnesses below are nonempty. In particular they validate the almost sure theory even with the universal modality. No convergence law is used.

**Theorem.** The following conditions are equivalent.

1. FMP in the basic language.
2. FMP with an additional universal box $U$.
3. Every basic formula of ordinary modal depth exactly three outside the basic almost sure logic has a finite basic counterframe as above.
4. The same assertion restricted to formulas of depth exactly three of the form
   $$
   \neg\Box\Box g,\qquad g\text{ a Boolean combination of }p_i,\Diamond p_i.
   $$
5. For every finite alphabet and every such $g$, if the probability of a valuation making $g$ true everywhere does not tend to zero, then some positive image has such a valuation.
6. For each fixed finite alphabet, with probability tending to one **all** valuations on the sampled frame have the following property. There is a valuation on a positive image whose set of rows is a nonempty subset of the old set of rows. A row records all truths of $p_i,\Diamond p_i$ at one point.

In (6) one may equivalently require a specified old row to survive, or even require equality of row sets. In (5) the rule $g$ is just a truth table of permitted rows. It need not specify which rows occur or how often. The number of letters is unbounded across rules. The equivalences concern properties quantified over **all** finite alphabets. They do not identify the different requirements on a single fixed alphabet.

The following are the main Lean entry points.

| File | Declarations |
|---|---|
| [DepthThreeReduction](../RandomKripke/DepthThreeReduction.lean) | `compile_valid`, `fmp_iff_matrix`, `fmp_iff_depth_three`, `obstruction_depth_three` |
| [RootedRowReduction](../RandomKripke/RootedRowReduction.lean) | `simultaneous_observations`, `fmp_iff_row_property`, `pointed_iff_full_rows` |
| [CapacityEquivalence](../RandomKripke/CapacityEquivalence.lean) | `fmp_iff_all_capacities`, `fmp_iff_coloured_principle` |
| [LocalRuleReduction](../RandomKripke/LocalRuleReduction.lean) | `relay_encode`, `relay_decode`, `fmp_iff_some_rows`, `fmp_iff_local_rules`, `fmp_iff_forbid_rule` |

## Why three levels suffice

On frames where every ordered pair is connected by a walk of length exactly two, $U$ agrees with $\Box\Box$. Such frames occur with high probability. Every nonempty positive image also has this property, by the centre theorem. First replace $U$ in an arbitrary input by the double box. Call the resulting basic formula $a$.

Use a separate letter $v_b$ for each distinct subformula $b$ of $a$. The leaf letters of this representation serve as the input valuation. Write $E$ for the conjunction of the defining equations for the other letters. For example
$$
 v_{\neg b}\leftrightarrow\neg v_b,\quad
 v_{b\land c}\leftrightarrow(v_b\land v_c),\quad
 v_{\Diamond b}\leftrightarrow\Diamond v_b.
$$
The validity of $(U E)\to v_a$ on **any** frame is equivalent to the validity of $a$. Given a countervaluation of $a$, assign actual subformula truths to the letters. Conversely, if the equations hold throughout the frame, induction recovers all these truths from the leaf letters. This argument changes the valuation and can use additional propositional letters.

Consequently it suffices to handle matrices $(\Box\Box g)\to p_i$ with $g$ as above. There is a qualification about the return trip. A finite validator of the basic logic need not have the two-step property on the whole frame. Apply [`lift_basic_failure`](../RandomKripke/AlmostSureFMP.lean) to the localized formula instead. It extracts a positive image refuting the universal version. There we can read the equations and undo the first localization. This proves the reverse implication for arbitrary inputs. The [depth-two theorem](../RandomKripke/DepthTwo.lean) takes care of all smaller depths, so any failure is witnessed at depth exactly three.

## Removing the specified point

A countervaluation of the matrix makes $g$ true everywhere and $p_i$ false somewhere on a two-step frame. Introduce two fresh letters $r,s$ and impose everywhere the **single** rule
$$
 g\land\Diamond s\land(s\to\Diamond r)\land(r\to\neg p_i).
$$
Mark one failing point by $r$ and label its predecessors by $s$. Every point hits $s$ by the two-step property. In the other direction, from any point of a nonempty frame realizing this rule follow an edge to $s$ and then one to $r$. The resulting point falsifies $p_i$. On a positive image the matrix therefore fails. This proves that (5) suffices for FMP.

For a rule $g$ occurring with positive limsup, $\neg\Box\Box g$ is outside the basic almost sure logic. A finite basic counterframe for it gives a positive image realizing $g$ by applying `lift_basic_failure` to $\neg U g$. When the forbidden formula has depth below three we can again use the depth-two theorem. This proves that (4) suffices for (5). The forward implication to (4) follows from basic FMP.

## Row sets and extra colours

The [previous fixed-image criterion](ALMOST_SURE_FMP.md) follows from either FMP. For any finite list of observations, form the conjunction specifying a signed truth vector. If the negation of this conjunction is almost surely valid, the vector is absent with high probability. Otherwise the criterion provides a positive image realizing the vector. There are only finitely many vectors, so this works simultaneously for every valuation and point with high probability.

Apply this to the observations $\neg U\neg\delta$ for the finitely many complete row descriptions $\delta$. The truth vector records the entire row set, proving even the equality version of (6). Conversely any nonempty subset of an allowed set still satisfies the rule. Thus (6) implies (5).

An equivalent problem keeps the colours from [the multiplicity draft](COLOUR_CAPACITY.md). For every fixed number of tests and every fixed finite colour bound, require simultaneous transfer to a positive image. Encode colours by extra one-hot letters. Equality of the expanded row sets gives equality of the coloured rows after forgetting hits on the new letters. Conversely use the full original row as the colour. A map from image points back to old points that preserves test hits and covers all these colours supplies the required rows. This proves necessity as well as sufficiency of the unrestricted versions of `capacityPrinciple` and `colouredPrinciple`. It gives no uniform bound on the order of a witness as the alphabet grows.

## A finite search consequence

Call a nonempty support recurrent if some valuation realizes exactly that support with positive limsup. Every positive image realization is recurrent by pulling the valuation back. For fixed alphabet size the allowed-set problem reduces to the inclusion-minimal recurrent supports. Indeed recurrence of any allowed family gives a recurrent subset by a finite union bound. Pass to a minimal one. Conversely, an image realizing any subset of a minimal recurrent support must realize it exactly. This last observation is a finite argument. The next [classification draft](TWO_BIT_RULES.md) tabulates this boundary for two letters.

Run `python experiments/verify_row_reduction.py --replay` to rebuild the Lean dependency graph, check theorem signatures, audit dependencies, replay proofs and run the finite audits. The latter do not verify the asymptotic estimates.
