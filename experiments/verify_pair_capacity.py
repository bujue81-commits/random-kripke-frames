"""Check the fixed-test equivalences and the complete two-test draft."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_palette_capacity import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.TestFragment")
CLAIMS = EARLIER + """
example (d : Nat) : testFMP d ↔ colouredPrinciple (allTests d) :=
  test_fmp_iff_colours d
example (d : Nat) : testFMP d ↔ atomicTestFMP d :=
  test_fmp_iff_atomic d
example (rich : colouredPrinciple (allTests 2)) (T : Fin 2 → Formula) (a : Formula)
    (h : testsIn T a) (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (S : Fin k → Fin k → Prop), validatesTheory S fairFormula ∧ ¬ valid S a :=
  all_pair_fmp rich T a h bad
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity',
                 'row_sieve', 'local_rules', 'colour_recovery', 'guarded_systems',
                 'palette_capacity', 'pair_capacity'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
