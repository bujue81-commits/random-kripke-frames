# Small Central Kripke Frames | Review copy 0.3

Start with paper/SMALL_CENTRAL.pdf. The two TeX files in paper compile together with Tectonic. The model has independent directed edges and loops with probability one half. The targets are fixed finite central frames.

## Change from 0.2

Appendix C now requires divergence of the tested mean explicitly. The former bounds on I and w alone gave only exp(-0.06 L) as a lower bound on their product. The added paragraph checks the actual parameters separately in every application. No classification changed.

## Reproduction

Use Python 3.11 or later with assertions enabled. No third-party modules are needed. From experiments run

    python standalone_referee.py
    python integrated_census.py
    python final_five_audit.py

The first program implements the structural rules independently of the project modules, generates exceptional codes from missing arrows and reads the CSV only for final comparison. The second uses the original predicates. The third checks orbit coverage, constants, sample log means and the CSV. Preserve leading zeroes in the first CSV column.

Expected five-point totals are 2966 zero, 74 one and 4 oscillating. All finite checks assume the mathematical correctness of the asymptotic rules.

## Questions for reviewers

1. Does the disjoint-candidate estimate in Appendix C remain uniform after restricting both auxiliary pools?
2. In Appendix D, case II, are all coordinates in the conditional row and reverse-column tests independent across the indicated blocks? Check which conclusions use strong witnesses while conditioning only on the weak event.
3. In Appendix F, check the exclusion of multiple marks, the relative normal approximation near the left edge and the cumulative error in the joint void recursion.
4. Are earlier results on modified kernels equivalent to any of these fixed image events? The draft makes no priority claim.

This is an internal review copy. It has not received external referee approval.
