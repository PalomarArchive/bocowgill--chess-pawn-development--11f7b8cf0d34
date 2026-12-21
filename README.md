# Pawn development and strategy transfer in ordinary chess

**Bo Cowgill**

A formally verified game-theoretic opening guarantee and counting bound for orthodox chess. Working paper forthcoming.

If Black uses the first eight moves to advance each pawn once, with exactly one double advance chosen by Black, White has a strategy guaranteeing at least a draw. White can use either all single advances or exactly one double advance, with its own choice fixed in advance of Black's responses. Black may choose the order and the double advance adaptively, and may play arbitrarily after the eight-move opening.

The result extends to any selection of files and any proper subset of mandatory double advances. A separate theorem shows that among the **65,536** distinct boards after both sides advance all eight pawns once, at most **39,203** admit a forced Black win. At least **26,333** therefore admit a White nonloss strategy.

The bound follows from legal pawn extensions, color exchange, and the degrees of a bipartite comparison graph. It is sharp for the abstract comparison law. The actual count of winning chess positions and the identity of the promised opening choice remain open.

## Formal results

The self-contained [Challenge](Challenge.lean) gives precise rules and seven declarations, proved in [PawnPublication.lean](ChessPerfectPlay/StrategyTransfer/PawnPublication.lean).

| Declaration | Content |
| --- | --- |
| `reachable_boards` | Every pair of subsets and orders gives a reachable White-to-move history with clock zero. The board map is injective. |
| `menu_dichotomy` | A fixed White subset guarantees nonloss or a fixed extension guarantees a White win against the whole Black menu. Each menu response is realizable. |
| `eight_pawn_policy` | The concrete eight-pawn nonloss guarantee. |
| `general_count` | General upper bound on Black-winning entries. |
| `full_nonloss_count` | At most 39,203 Black wins and at least 26,333 White nonloss entries. |
| `abstract_ceiling_sharp` | The ceiling is attainable by an abstract outcome table satisfying the transfer law. |
| `abstract_menu_characterization` | Characterizes menus with a safe row in every table satisfying the law of an irreflexive extension relation. |

Read the [research note](research-note.md) for the proof, the [novelty audit](novelty-audit.md) for the earlier partial strategy-stealing counts and one-file result, and the [verification report](verification/REPORT.md) for local verification and limitations.

Full histories include announced and immediate optional draw claims, fivefold repetition, the 75-move automatic rule, dead position, and checkmate precedence. The continuation strategy is an existence result and its construction uses optimal play. The restriction on Black's first eight moves is essential to the opening guarantee. The unrestricted initial value of chess remains an open question.

## Verification

The proof pins Lean 4.35.0 and Mathlib at the commit in `lake-manifest.json`.

```sh
lake --wfail build Solution
lake env lean scripts/Audit.lean
lake env lean scripts/NegativeControls.lean
python3 scripts/make-challenge.py --check
python3 -m pip install -r requirements.txt
python3 scripts/check-boards.py
bash scripts/verify-comparator.sh
```

For local verification on macOS, the verification script also supports explicit trusted local exports. The hosted preflight must use Palomar's sandbox.

OpenAI Codex was used to formalize the results in Lean. Source provenance is recorded in [source-provenance.json](source-provenance.json). Released under [Apache-2.0](LICENSE) with upstream attribution in [NOTICE](NOTICE).
