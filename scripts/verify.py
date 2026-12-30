"""Validate repository metadata, source layout and Lean policy. Run from the root."""
import json
import re
import subprocess
from pathlib import Path
import yaml

paths = [Path(p) for p in subprocess.check_output(["git", "ls-files", "-z"]).decode().split("\0") if p]
assert paths and all(p.is_file() and not p.is_symlink() for p in paths)
f = Path("formalization.yaml")
assert f in paths and f.is_file() and not f.is_symlink()
doc = yaml.safe_load(f.read_text())
assert doc["version"] == "v0.4"
assert doc["project"]["authors"] == ["Hirofumi Nakano"]
assert doc["project"]["responsible_maintainers"] == ["Hirofumi Nakano"]
url = "https://github.com/nakanoh/hajos-l4-blowup-bounds"
assert doc["project"]["repository"] == doc["repository"]["url"] == url
commit = "d3dbc6f0a6e87ee69238d653b045db30ca5a6c63"
path = "FormalConjectures/Wikipedia/HajosConjecture.lean"
src = doc["sources"][0]
assert src["commit"] == commit and src["path"] == path
assert src["id"] == "google-deepmind/formal-conjectures@" + commit
assert src["location"] == f"https://github.com/google-deepmind/formal-conjectures/blob/{commit}/{path}"
alias = "\u306a\u304b\u306e"
assert alias not in Path("README.md").read_text()
lic = Path("LICENSE").read_text()
assert "Copyright 2026 Hirofumi Nakano" in lic and "Apache License" in lic
assert all(t not in lic for t in (alias, "nakanoh", "[yyyy]", "[name of copyright owner]"))
assert doc["project"]["license"] == "Apache-2.0"
print("METADATA PASS regular=true version=v0.4 authors=maintainers=['Hirofumi Nakano'] license=Apache-2.0")
print("SOURCE PASS", src["location"])
data = json.loads(Path("comparator.json").read_text())
assert set(data) == {"challenge_module","solution_module","theorem_names","permitted_axioms"}
assert (data["challenge_module"],data["solution_module"]) == ("Challenge","Solution")
assert data["permitted_axioms"] == ["propext","Quot.sound","Classical.choice"]
names = data["theorem_names"]
assert names and len(set(names)) == len(names)
assert [d["declaration"] for d in doc["status"]["main_results"]] == names
assert [d["lean"] for d in doc["alignment"]["statements"]] == names
assert doc["status"]["sorry_count"] == doc["status"]["sorry_in_definitions"] == 0
assert doc["status"]["axioms"] == data["permitted_axioms"]
print(f"COMPARATOR keys={len(data)} targets={len(names)} permitted_axioms={data['permitted_axioms']}")
modules = [f for f in paths if f.suffix == ".lean"]
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b")
total = 0
for f in modules:
    body = f.read_text()
    assert body.splitlines()[0] == "module", f
    if f.name != "Challenge.lean":
        assert not forbidden.search(body), f
    else:
        assert forbidden.findall(body) == ["axiom", "axiom"]
        imports = re.findall(r"^(?:(?:public|meta) )*import\s+([^\n]+)", body, re.M)
        assert imports and all(x.startswith("Mathlib.") for x in imports)
    lines = len(body.splitlines())
    total += lines
    assert lines <= 10000, f
    if f.name == "Challenge.lean":
        assert lines <= 1000 and f.stat().st_size <= 100 * 1024
        print(f"CHALLENGE lines={lines} bytes={f.stat().st_size}")
assert "allowNonModules" not in Path("lakefile.toml").read_text()
print(f"LEAN modules={len(modules)} lines={total} solution_forbidden_tokens=0 specification_declarations=2 symlinks=0 missing_headers=0")
leaks = re.compile(r"/(?:working[_]dir|work[s]pace|ho[m]e|ro[o]t|m[n]t/data|t[m]p|Users)/|"
                   r"@gma[i]l\.com|gh[pousr]_[a-zA-Z0-9]{25,}|github[_]pat_[a-zA-Z0-9_]{25,}|"
                   r"https?://[^\s/]*palomar[^\s]*/submi[st][^\s]*")
for f in paths:
    assert not leaks.search(f.read_text()), f
print("SOURCE_SCAN local_paths=0 secret_patterns=0 private_submission_links=0")
workflow = Path(".github/workflows/verify.yml").read_text()
for value in ("--inadvisably-no-"+"sandbox", "|"+'| true', "continue-on-error:"+" true"):
    assert value not in workflow and value not in Path("scripts/replay.sh").read_text()
assert "apparmor_parser -r" in workflow and "lake comparator" in workflow
assert not re.search(r"\b[a-f0-9]{64}\b", workflow)
print("WORKFLOW ubuntu-24.04 profile=required bypasses=0 fixed_hashes=0")
