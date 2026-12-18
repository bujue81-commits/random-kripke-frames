"""Check the palette equivalences, the disjoint guard and the earlier results."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_colour_recovery import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.PaletteReduction")
CLAIMS = EARLIER + """
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔
    ∀ d, fairLimit (fun n R => 0 < n → ∀ c : Fin n → Fin d,
      ∃ (k : Nat) (D : Fin k → Fin k → Prop) (f : Fin k → Fin n),
        0 < k ∧ positiveImage D ∧ copyRows R (colourClasses c) D f) :=
  fmp_iff_palette u
example (u : Bool) :
    finiteFrameProperty u (almostSureLogic u) ↔ ∀ d, capacityPrinciple (exclusiveTests d) :=
  fmp_iff_exclusive u
example (rich : colouredPrinciple (exclusiveTests 2))
    {T : Fin 2 → Formula} {a : Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (disjointGuard T a)) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧
      ¬ valid S (disjointGuard T a) ∧ positiveImage S :=
  disjoint_pair_fmp rich test closed bad
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems',
                 'palette_capacity'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
