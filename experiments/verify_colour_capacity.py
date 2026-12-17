"""Check the many-letter reduction; the probabilistic premise is a hand proof."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean
from verify_two_test_tables import CLAIMS as EARLIER

MODULES = dependencies("RandomKripke.ColourCapacity")
CLAIMS = EARLIER + """
example {d : Nat} {G : Restriction d} (rich : colouredPrinciple G) :
    ∀ b, fairLimit (fun m R => ∀ P, G m R P → supplies R P b) :=
  coloured_capacity rich
example {d : Nat} {G : Restriction d} (enough : capacityPrinciple G)
    {a : Formula} {T : Fin d → Formula} (tests : testsIn T a)
    (bad : ¬ fairLimit (fun m R => ∀ V, G m R (fun i => holds R V (T i)) →
      ∀ x, holds R V a x)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), (∀ b, fairFormula b → valid D b) ∧
      ¬ valid D a ∧ positiveImage D := capacity_fmp enough tests bad
example (rich : colouredPrinciple comparableRestriction)
    {a : Formula} {T : Fin 2 → Formula} (test : testsIn T a)
    (closed : ∀ i, testsIn T (T i)) (bad : ¬ fairFormula (inclusionGuard T a)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), (∀ b, fairFormula b → valid D b) ∧
      ¬ valid D (inclusionGuard T a) ∧ positiveImage D :=
  guarded_pair_fmp rich test closed bad
example (rich : colouredPrinciple coveredPairs)
    {a : Formula} {T : Fin 2 → Formula} (tests : testsIn T a)
    (bad : ¬ fairLimit (fun m R => ∀ V,
      coveredPairs m R (fun i => holds R V (T i)) → ∀ x, holds R V a x)) :
    ∃ (k : Nat) (D : Fin k → Fin k → Prop), validatesTheory D fairFormula ∧
      ¬ valid D a ∧ positiveImage D := covered_pair_fmp rich tests bad
"""


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay='--replay' in sys.argv[1:], modules=MODULES, claims=CLAIMS)
    for name in ('test_assignments_audit', 'two_test_decision', 'colour_capacity'):
        subprocess.run([sys.executable, str(ROOT / 'experiments' / (name + '.py'))],
                       cwd=ROOT, check=True)
