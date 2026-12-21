# Standalone verification report

Prepared 21 December 2026 for the standalone repository
`bocowgill/chess-pawn-development`. The responsible author confirmed
review and authorized GitHub publication.

## Compared declarations

The seven [Challenge](../Challenge.lean) targets are proved in
[PawnPublication.lean](../ChessPerfectPlay/StrategyTransfer/PawnPublication.lean).

- Reachable board family and injectivity.
- General menu dichotomy with proper-subset hypothesis, order-uniform
  choice, one legal White strategy per order, and legal opponents
  realizing every menu response and order.
- The eight-pawn restricted-opening nonloss guarantee.
- The general binomial upper bound on the number of Black wins.
- The numerical Black-win upper bound and White-nonloss lower bound.
- Abstract ceiling sharpness.
- Abstract irreflexive menu characterization.

The presentation uses the direct pawn coordinates and the actual Game.play
history fold. The proofs identify these definitions with the original
W008 schedule and Line.run. The count complement uses the clock-zero
winning/nonloss equivalences from W007. The nonvacuity clauses are
derived using legal scripted plans and actual paired-line realization.

## Local validation

| Check | Result | Evidence |
| --- | --- | --- |
| Frozen W007 and W008 evidence | PASS, 1,041 and 184 entries | [Original integrity](history-integrity.txt) |
| Exact imported source closure | PASS, 44 inherited modules and two presentation modules | [Fidelity](fidelity.txt) |
| Original theorem port, Lean 4.35 | PASS, warnings treated as errors | [Port build](port-build.txt) |
| Solution and self-contained Challenge build | PASS | [Comparator log](comparator.txt) |
| Full source axiom audit | PASS, 46 modules, 1,895 constants, 1,194 theorem constants | [Axioms](axioms.txt) |
| Exact statement comparison and independent kernels | PASS, verified con-ron, NanoDa and Lean | [Comparator log](comparator.txt) |
| Negative controls | PASS, vacuous menu and non-sharpenable abstract bound | [Controls](negative-controls.txt) |
| Independent board histories and symmetry edges | PASS, 65,536 boards and 262,144 comparisons | [Replay](boards.txt) |
| Metadata v0.4 schema, taxonomy and target axioms | PASS | [Metadata](metadata.txt) |
| Curated footprint, package links and hashes | PASS | `verification/package-check.txt` |

All seven theorems depend precisely on the permitted standard axioms
propext, Classical.choice and Quot.sound. The 747-line, 29,085-byte
Challenge includes seven intentional placeholders and exceeds the
preferred line count while satisfying the hard limits (1,000 lines and
100 KiB). Solution uses only complete proofs. The full import-closure
audit includes private theorem and definition constants.
The first exact Comparator attempt found generated numeric-literal
proof constants with different names across modules. The explicit
index definition uses Fin.mk with the modular rank and Nat.mod_lt,
and the port proofs verify the resulting identical actual moves.
The final comparison passed.

Con-ron accepted 7,734 declarations in verified mode and the final
Comparator returned `Your solution is okay!`. This used the local
trusted source exports with the Linux sandbox disabled on macOS.
The official hosted, sandboxed preflight remains outstanding.

The independent python-chess replay constructed every board using
actual alternating legal moves in ascending file order, checked
another 25 combinations under different orders, and verified every
extension and reflected position. It also verified the abstract
extreme table and numerical count. It does not evaluate forced wins
or decide general dead positions. Those parts of the result are
proved by Lean with the full game semantics. The first Python
attempt exposed the older interpreter's lack of int.bit_count;
the corrected implementation precomputes finite mask cardinalities.

The [novelty audit](../novelty-audit.md) records Buchanan's 2015
counting antecedent and the 2019 one-file example. The full 2015
feenschach article remains unavailable for comparison. Exact priority
of the general multi-file result is unconfirmed. The abstract
sharp ceiling is relative to the outcome-table law alone, and the
ordinary chess counts and unrestricted game value remain unknown.

Source hashes and the explicit presentation extensions are recorded
in [source-provenance.json](../source-provenance.json).
The verified proof sources and complete package are SHA-256 bound by
`verification/verified-proof.sha256` and
`verification/final-package.sha256`.
Metadata is author-reviewed. Bo Cowgill confirmed his review of this
standalone result and his responsibility as author and maintainer.
