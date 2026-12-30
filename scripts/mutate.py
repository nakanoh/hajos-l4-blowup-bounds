"""Demand a typed rejection of each changed statement with the proof fixed."""
from pathlib import Path
import subprocess, re

source = Path("Solution.lean").read_text()
cases = [
    ("five_six", "k = 5 ∨ k = 6", "k = 5 ∨ k = 7"),
    ("lower_bounds", "7 ≤ k", "8 ≤ k"),
    ("lower_bounds", "13 ≤ Fintype.card V", "14 ≤ Fintype.card V"),
    ("catlin_thirteen", "((7 : ℕ) : ℕ∞)", "((8 : ℕ) : ℕ∞)"),
    ("least_pair", "(7, 13)", "(7, 12)"),
    ("least_pair", "(7, 13)", "(6, 13)"),
]

def run(s):
    return subprocess.run(["lean","--stdin"], text=True,input=s,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)

run(source).check_returncode()
print("control=accepted")
for name, old, new in cases:
    start = source.index("theorem " + name + " ")
    end = source.index(" :=", start)
    statement = source[start:end]
    assert statement.count(old) == 1
    changed = source[:start] + statement.replace(old, new) + source[end:]
    result = run(changed)
    print(f"{name} [{old}] changed to [{new}] exit={result.returncode}")
    print(result.stdout, end="")
    assert result.returncode == 1
    assert re.search(r"mismatch|unsolved goals|omega could not prove|failed|expected to have type", result.stdout, re.I)
    print(f"REJECT {name}",flush=True)
print(f"mutations={len(cases)} rejected={len(cases)} false_accept=0")
