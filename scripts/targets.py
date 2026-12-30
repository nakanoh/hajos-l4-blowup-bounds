"""Generate Lean queries or check the exact dependency sets from their output."""
import json
import re
import sys
from pathlib import Path

spec = json.loads(Path("comparator.json").read_text())
targets = spec["theorem_names"]
if len(sys.argv) == 1:
    print("module")
    print("import Solution")
    for name in targets:
        print("#check", name)
        print("#print axioms", name)
else:
    output = Path(sys.argv[1]).read_text()
    found = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", output)
    assert [name for name, _ in found] == targets, found
    for name, entries in found:
        assert set(a.strip() for a in entries.split(",")) == set(spec["permitted_axioms"]), name
    print("AXIOM_SETS PASS count=" + str(len(found)))
