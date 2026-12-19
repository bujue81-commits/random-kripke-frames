"""Check the mark cap and required hits, then test the separate finite constructions."""
import subprocess
import sys

from verify_characteristic_gap import dependencies
from verify_missing_edges import ROOT, check_lean

CLAIMS = """
open RandomKripke
example : fairLimit (fun _ R => markCapacity R) := fair_mark_capacity
example {m : Nat} {D : Fin m → Fin m → Prop} (pos : positiveImage D) :
    markCapacity D := positive_mark_capacity pos
example : fairLimit (fun _ R => markCoverage R) := fair_mark_coverage
example {m : Nat} {D : Fin m → Fin m → Prop} (pos : positiveImage D) :
    markCoverage D := positive_mark_coverage pos
"""

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    check_lean(replay=True, modules=dependencies("RandomKripke.ReserveSupport"), claims=CLAIMS)
    for script in ("reserve_support.py", "reserve_critical.py", "reserve_order.py"):
        subprocess.run([sys.executable, str(ROOT / "experiments" / script)],
                       cwd=ROOT, check=True)
