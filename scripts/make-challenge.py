#!/usr/bin/env python3
"""Extract self-contained statements from the pinned rule and presentation files."""
import argparse
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
chess = root / "ChessPerfectPlay/Chess5154"
transfer = root / "ChessPerfectPlay/StrategyTransfer"
parser = argparse.ArgumentParser()
parser.add_argument("--check", action="store_true")
args = parser.parse_args()


def between(directory, name, start, end):
    src = (directory / (name + ".lean")).read_text()
    begin = src.index(start)
    return src[begin:src.index(end, begin)].rstrip()


frozen = (chess / "Frozen.lean").read_text()
license_header = frozen[:frozen.index("module")].rstrip()
board = frozen[frozen.index("namespace Chess\n"):frozen.index("/-- White has a strategy that guarantees")].rstrip()
seat = between(chess, "Play", "def seat ", "\n/-- A fixed legal policy")
wins = between(chess, "Reset", "def WinsFrom ", "\ntheorem WinsFrom.excludes")
avoids = between(chess, "Sanctuary", "def AvoidsFrom ", "\ntheorem avoidsFrom_initial")
law = between(transfer, "Menus", "structure Law ", "\n/-- Either the original row")
secured = between(transfer, "Menus", "def Secured ", "\n/-- Sharp")
raise_def = between(transfer, "Degree", "def raise ", "\ntheorem change")
cell = between(transfer, "Degree", "abbrev Cell ", "\ndef edge")
region = between(transfer, "Capacity", "noncomputable def region ", "\n@[simp]")
count = between(transfer, "Penalty", "noncomputable def count ", "\nnoncomputable def behind")
definitions = between(transfer, "PawnStatements", "namespace Chess.PawnDevelopment", "\nend Chess.PawnDevelopment")
targets = ["reachable_boards", "menu_dichotomy", "eight_pawn_policy", "general_count",
           "full_nonloss_count", "abstract_ceiling_sharp", "abstract_menu_characterization"]
proof = (transfer / "PawnPublication.lean").read_text()
claims = []
for name in targets:
    match = re.search(r"^theorem " + name + r"\b[\s\S]*?(?= := by)", proof, re.M)
    assert match, name
    claims.append(match.group() + " := by\n  sorry")
header = """module

public import Mathlib

@[expose] public section

/-!
# Pawn development and strategy transfer in ordinary chess

Select k files by an injection into the eight board files. Each side
pushes each selected pawn once from its starting rank, with single
or double advances chosen by subsets, and independently chosen file
orders. The statements count boards after the resulting 2k plies.
Strategies otherwise use the full history-aware game rules.

A reply menu allows Black's set of double advances to be any extension
of U by one file, in any order. The result gives one White set before
either order is specified and one legal White strategy per White order.
Every menu member and order is attainable by a legal Black strategy.
The final two statements concern the abstract transfer law alone.
-/"""
matrix = "\n\n".join([
    "namespace StrategyTransfer.Matrix\nopen Finset\nuniverse u",
    "section\nvariable {X : Type u}",
    law, secured, "end",
    "section\nvariable {ι : Type u} [DecidableEq ι]",
    raise_def, "end", cell,
    "section\nopen Classical\nvariable {ι : Type u} [Fintype ι]",
    region,
    "variable [DecidableEq ι]",
    count, "end\nend StrategyTransfer.Matrix"
])
challenge = "\n\n".join([
    license_header, header, board, seat, wins, avoids, "end Chess",
    matrix, definitions, *claims, "end Chess.PawnDevelopment"
]) + "\n"
config = {"challenge_module": "Challenge", "solution_module": "Solution",
          "theorem_names": ["Chess.PawnDevelopment." + name for name in targets],
          "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}
encoded = json.dumps(config, indent=2) + "\n"
if args.check:
    assert (root / "Challenge.lean").read_text() == challenge
    assert (root / "comparator.json").read_text() == encoded
else:
    (root / "Challenge.lean").write_text(challenge)
    (root / "comparator.json").write_text(encoded)
assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100 * 1024
print(f"{len(targets)} exact targets, {len(challenge.splitlines())} lines, {len(challenge.encode())} bytes")
