#!/usr/bin/env python3
"""Verify the exact curated closure and the pinned original and compatible sources."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--original", type=Path)
args = parser.parse_args()
manifest = json.loads((root / "source-provenance.json").read_text())
config = json.loads((root / "comparator.json").read_text())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def port(s):
    imports = list(re.finditer(r"^import .+$", s, re.M))
    first, last = imports[0].start(), imports[-1].end()
    s = s[:first] + "module\n\n" + s[first:last].replace(
        "import ", "public import "
    ) + "\n\n@[expose] public section" + s[last:]
    aliases = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
               "if_true": "ite_true", "if_false": "ite_false",
               "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right",
               "Nat.strong_induction_on": "Nat.strongRecOn"}
    for a, b in aliases.items():
        s = re.sub(r"(?<![\w.])" + re.escape(a) + r"(?![\w.])", b, s)
    return s


prior_records = {}
inventories = {}
if args.original:
    original = args.original.resolve()
    for ws, name in (("w007", "W007-chess-5154"), ("w008", "W008-strategy-transfer")):
        path = original / "workstreams" / name / "evidence/snapshot.sha256"
        assert digest(path) == manifest[ws + "_manifest_sha256"]
        inventories.update({n: h for h, n in
                            (line.split("  ", 1) for line in path.read_text().splitlines())})
    prior = original / "submissions/chess-lost-wins"
    prior_records = {r["path"]: r for r in json.loads(
        (prior / "source-provenance.json").read_text())["files"]}

paths = set()
for r in manifest["files"]:
    p = root / r["path"]
    paths.add(p)
    assert digest(p) == r["ported_sha256"], p
    if args.original:
        old = original / r["path"]
        assert digest(old) == inventories[r["path"]] == r["original_sha256"], p
        if r["method"] == "exact prior chess-lost-wins port":
            assert prior_records[r["path"]]["original_sha256"] == r["original_sha256"]
            assert digest(prior / r["path"]) == prior_records[r["path"]]["ported_sha256"] == digest(p)
        else:
            assert port(old.read_text()) == p.read_text(), p
for r in manifest["new_modules"]:
    p = root / r["path"]
    assert digest(p) == r["sha256"], p
    paths.add(p)
assert len(manifest["files"]) == 44 and len(manifest["new_modules"]) == 2
assert paths == set((root / "ChessPerfectPlay").rglob("*.lean"))

seen = set()


def visit(module):
    if module in seen or not module.startswith("ChessPerfectPlay."):
        return
    seen.add(module)
    p = root / (module.replace(".", "/") + ".lean")
    for imp in re.findall(r"^public import (.+)$", p.read_text(), re.M):
        visit(imp)


visit("ChessPerfectPlay.StrategyTransfer.PawnPublication")
assert {root / (m.replace(".", "/") + ".lean") for m in seen} == paths
subprocess.run([sys.executable, str(root / "scripts/make-challenge.py"), "--check"], check=True)
challenge = (root / "Challenge.lean").read_text()
assert re.findall(r"^(?:public )?import (.+)$", challenge, re.M) == ["Mathlib"]
assert challenge.count("\n  sorry\n") == len(config["theorem_names"]) == 7
assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024
assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
for p in [*root.glob("*.lean"), *paths, *root.glob("scripts/*.lean")]:
    source = p.read_text()
    assert re.search(r"^module\s*$", source, re.M), p
    assert len(source.splitlines()) <= 10000, p
    if p.name == "Challenge.lean":
        continue
    code = re.sub(r"/-[\s\S]*?-/", "", source)
    code = re.sub(r'--[^\n]*|"[^"\n]*"', "", code)
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool)\b|(?m:^\s*axiom\s)", code), p
print("PASS 44 inherited modules and two presentation modules; exact import closure and Challenge limits")
if args.original:
    print("PASS original W007/W008 inventories, 29 exact prior ports and 15 regenerated module-system ports")
