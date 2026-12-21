# Pawn development and strategy transfer in ordinary chess

Bo Cowgill · Working paper forthcoming

## 1. Opening family and actual strategies

Fix an injection from a finite set F of k coordinates into the eight physical files. Choose subsets X and Y of F and two independent orders of F. White and Black alternate, each moving the pawn on the next file of their own order from its home square, two squares if its coordinate belongs to X or Y respectively, and one otherwise. Let G(X,Y) be the actual history after the 2k plies. The board diagram P(X,Y) depends on the subsets, and the raw en passant target may depend on the last Black move.

Every such history is reachable in the game with the draw rules specified in Challenge.lean. The final clock is zero, the turn is White's, castling rights remain intact, and no pawn can capture en passant. Different pairs of subsets yield different board placements. Consequently there are exactly 4^k distinct placements, for any fixed pair of orders. The Lean theorem quantifies over both orders.

Fix a proper subset U of F. Define a menu M of Black's allowed double advances by M = {U ∪ {i} : i ∈ F \ U}. A conforming Black policy is any legal history-dependent strategy whose actual opening with the specified White plan uses an element of M and some ordering of F. It has arbitrary legal behavior on other branches and after the opening.

**Menu theorem.** Either White can use doubles U and guarantee an outcome other than a Black win against every conforming Black policy, or there is a particular X ∈ M such that White can use doubles X and force a win against every conforming Black policy. The selected set is fixed before the White order is specified. For each White order there is a single globally legal White strategy satisfying that opening specification on legal scheduled moves, and for every allowed Black subset and order a legal Black policy realizes the corresponding history. Since U is proper, for each White order at least one conforming Black strategy exists. The two alternatives can overlap.

For F equal to all eight files and U empty, White has nine candidate sets: the empty set and eight singletons. At least one guarantees nonloss against all Black strategies using precisely one double push, with no restrictions thereafter. The theorem supplies existence without identifying which candidate works.

## 2. Transfer law

Let A(X,Y) and B(X,Y) indicate that White and Black, respectively, have forced wins from G(X,Y). These predicates are disjoint. Each short White pawn at i ∉ X can legally advance a further square. Reflect ranks and exchange colors after that move. Its effective position is P(Y,X ∪ {i}). The clock is reset again.

The formal proof establishes both implications, for every i ∉ X:

- B(X,Y) implies A(Y,X ∪ {i}).
- B(Y,X ∪ {i}) implies A(X,Y).

For the first, a Black win has to work against the further advance. For the second, White may choose the further advance. The change of side to move and color exchange are both essential. In the formal proof the comparison is made through the reduced predicate Threat, then lifted back to full reachable histories using wins_after_reset. This addresses the possible raw en passant target, repetitions and all later draw claims.

If every Y in M satisfies ¬B(U,Y), choose the U plan. Otherwise choose a Y₀ in M with B(U,Y₀). The first implication gives A(Y₀,Y) for every Y in M. Choose the Y₀ plan. Legal scripted policies follow their own order with an optimal legal fallback and no dependency on the opponent's order. The full-history outcome lemmas in FileBook and FileMenu prove the uniform guarantee, with witnesses of ResultsIn.

## 3. Counting bound

Put d(X,Y) = |Y| − |X|. Form an undirected graph of subset pairs by joining (X,Y) to (Y,X ∪ {i}) for i ∉ X. The other neighbors of (X,Y) are (Y \ {j},X) for j ∈ Y. These two lists are disjoint by cardinality. The degree is k−|X|+|Y| = k+d, and d changes to 1−d across every edge. The graph has a bipartition by d>0 and d≤0. The transfer law makes every neighbor of a Black-winning vertex White-winning.

Let N count Black wins, L count Black wins in d>0, and M_k count vertices with d≤0. Each of the L vertices has at least k+1 neighbors, and each White-winning vertex in d≤0 has degree at most k. If T counts the latter vertices, then

    (k+1)L ≤ kT.

Disjointness gives T + N − L ≤ M_k. Therefore kN + L ≤ kM_k. For k>0 this implies N ≤ M_k. At k=0 the single-cell inequality is immediate.

Swapping X and Y pairs the positive and negative d classes. The ties correspond to k-subsets of two labeled copies of F, using X in the first copy and F \ Y in the second. Thus

    2N ≤ 2M_k = 4^k + binom(2k,k).

For k=8, binom(16,8)=12,870, so the bound is N≤39,203. In the actual clock-zero game, White nonloss is equivalent to the absence of a Black forced win. The complement gives 26,333 as a certified lower bound on White nonloss, including potential White wins. The count treats diagrams once each for any specified choice of the two orders.

| k | Distinct boards | Upper bound on Black wins | Lower bound on White nonloss |
| ---: | ---: | ---: | ---: |
| 1 | 4 | 3 | 1 |
| 2 | 16 | 11 | 5 |
| 3 | 64 | 42 | 22 |
| 4 | 256 | 163 | 93 |
| 5 | 1,024 | 638 | 386 |
| 6 | 4,096 | 2,510 | 1,586 |
| 7 | 16,384 | 9,908 | 6,476 |
| 8 | 65,536 | 39,203 | 26,333 |

The abstract table B(X,Y) iff d≤0 and A(X,Y) iff d>0 satisfies disjointness and both implications and attains M_k. This is sharpness relative to the two implications. Its chess realizability and the actual chess count are unknown. The original proof also establishes the imbalance penalty kN+L≤kM_k for the abstract table in [Penalty.lean](ChessPerfectPlay/StrategyTransfer/Penalty.lean).

## 4. Exact scope of menu guarantees

For an arbitrary irreflexive relation E on a type of choices, abstract predicates A,B satisfy the transfer law if they are disjoint and E(x,z) yields both B(x,y) ⇒ A(y,z) and B(y,z) ⇒ A(x,y).

A menu has a row avoiding B in every such table iff it lies among the successors of some x. Sufficiency is the menu argument. For necessity, when there is no such x choose for each x a menu member f(x) with ¬E(x,f(x)), choosing f(x)=x if x already belongs to the menu. Irreflexivity makes that choice possible, and f is idempotent. Define B(x,y) iff f(x)=y and A(x,y) iff f(x)≠y. If both B(x,y) and B(y,z) hold, then z=f(x) by idempotence, which precludes E(x,z). Hence the transfer law holds and every row x has a loss at its menu entry f(x). This construction is verified in [Menus.lean](ChessPerfectPlay/StrategyTransfer/Menus.lean).

## 5. Rule fidelity

The proof relies on the history-aware game in [Challenge.lean](Challenge.lean), based on the frozen Formal Conjectures chess rules. The FIDE draw conditions are represented as optional claims, automatic repetition and move-count draws, and checkmate priority.

- Ranks and RankMove keep all pawns on their own halves and prove legal further advances, with no checks against the home kings and no effective en passant target.
- Schedule establishes the validity of arbitrary paired orders by induction. FileBook constructs globally legal scripts whose opening prescription refers only to the player's own set and order.
- To show that the pawn configurations are live with respect to the dead-position rule, JoinMiddle extends them by legal cooperative pawn advances and a waiting knight move until both pawn walls are completed. A possible mate then follows by 1.gxf5 Kf7 2.Qxh5+ Kg7 3.Qg6#. HelpMate verifies the needed knight placements. This is a witness of possible checkmate.
- The short-prefix spacing argument and Line.reachable justify actual histories. The zero-clock reset equivalences in Reset give winning and nonloss claims over legal continuations, including optional repetition and move-count claims.

The rule audit and external comparisons are in [novelty-audit.md](novelty-audit.md). The bound is a mathematical consequence of the legal extension graph. It requires no original chess board evaluation and does not establish the value of the unrestricted standard start.

## 6. Relation to prior work

Buchanan's 2015 strategy-stealing counts on bishop-development and two-ply populations and PkT's 2019 restricted first-move puzzle are especially close antecedents. Here the contribution is a general subset-menu guarantee, a 4^k family of boards of orthodox chess, the specific finite counting bound, the associated abstract sharpness and criterion, and full-history formal proofs. Priority for these particular extensions remains unconfirmed. See the [detailed novelty audit](novelty-audit.md).
