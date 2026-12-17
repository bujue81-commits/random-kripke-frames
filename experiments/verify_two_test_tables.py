"""Rebuild the conditional FMP reduction and audit all support tables."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_test_assignments import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.TwoTestTables")
CLAIMS = EARLIER + """
example (cover : fairLimit (fun _ R => ∀ P Q, determinedTable R P Q →
    ∃ (k : Nat) (D : Fin k → Fin k → Prop) (L M : Fin k → Prop),
      (¬ fairLimit (fun _ G => ¬ ∃ f, mapsOnto G D f)) ∧ sameTable R P Q D L M))
    {p q a : Formula} (op : usesOnlyZero true p) (oq : usesOnlyZero true q)
    (flat : testsIn (fun _ : Fin 0 => p) p) (sub : testsIn (fun _ : Fin 1 => p) q)
    (one : usesOnlyZero true a) (tests : testsIn (twoOperands p q) a)
    (bad : ¬ fairFormula a) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), (∀ b, fairFormula b → valid D b) ∧
      ¬ valid D a ∧ ¬ fairLimit (fun _ G => ¬ ∃ f, mapsOnto G D f) :=
  two_test_fmp_of_tables cover op oq flat sub one tests bad
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for audit in ('test_assignments_audit.py', 'two_test_decision.py'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / audit)], cwd=ROOT, check=True)
