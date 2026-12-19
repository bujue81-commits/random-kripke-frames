"""Compile the uniform obstruction with its own dependency closure."""
from verify_characteristic_gap import dependencies
from verify_missing_edges import check_lean

if __name__ == "__main__":
    check_lean(replay=True, modules=dependencies("RandomKripke.UniformCraig"), claims="")
