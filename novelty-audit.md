# Novelty and rule audit

Prepared 21 December 2026. The proposed contribution consists of a
general pawn-development menu theorem in orthodox chess, bounds on
the number of Black wins in a specified family of openings, and two
exact results about the abstract comparison law.

## Closest antecedents

**Andrew Buchanan, 2015.** The publisher's contents index confirms
that his article *A chess mathematics original contribution* appeared
in feenschach, issue 214, starting on page 178. Buchanan's own online
account identifies July–August 2015, volume XXIV, pp. 178–180 and
reports a nonconstructive upper bound of six Black wins among the
25 positions after 1.e4 e5 and one bishop development by each side.
He also reports a bound of 304 Black wins out of the 400 possible
positions after one move by each side from the standard start.

The primary material inspected is the author's December 2015
MathOverflow answer, obtained via the public Stack Exchange API
(answer ID 226893), plus the publisher's indexed table of contents.
The full magazine article was not accessible in this search. Its
exact general lemmas, proof details and rule convention are unresolved
priority questions. This antecedent establishes prior counting
arguments using partial strategy stealing. The current population of
65,536 boards has a different definition and horizon from either
Buchanan population. The counts cannot be interpreted as improvements
on his numerical bounds. [Author's account](https://mathoverflow.net/a/226893) ·
[Publisher's index](https://feenschach.de/IHV/F2015-16.pdf#page=24).

**PkT, 10 February 2019.** A puzzle on Mathematics Stack Exchange
already treats Black compelled to start with 1...e5. Its proposed
argument chooses between 1.e4 and 1.e3 followed by 2.e4, depending
on the value of the symmetric board. Rank reflection and color
exchange preserve the relevant board geometry. Comments by Micah
and the original poster explicitly discuss effective en passant
and castling rights, and Ross Millikan comments that the same
reasoning works for any designated double pawn advance. This is
the same core one-file tempo argument as the k=1 case of the menu
theorem. It must be credited. The proposed entry extends the menu
to multiple choices of subsets and arbitrary file orders, and
provides a full-history formal proof. [Puzzle and discussion](https://math.stackexchange.com/questions/3107055/a-game-theoretic-chess-puzzle-proof-verification).

## Foundational context

Claude Shannon's 1950 paper *Programming a Computer for Playing
Chess*, §1, discusses trichotomy and the nonloss argument for the
symmetric variant permitting a pass. The current pawn maneuver
uses an actual legal chess move at a developed opening diagram.
Shannon also discusses the importance of board state, castling,
en passant and the 50-move rule, and simplifies repetition in that
discussion. [Primary paper](https://fermatslibrary.com/s/programming-a-computer-for-playing-chess).

Greg Bodwin and Ofer Grossman, *Strategy-Stealing is Non-Constructive*
(ITCS 2020), study the computational difficulty of finding guaranteed
winning moves in poset and symmetric Maker–Maker games. The present
nonconstructive theorem identifies a finite set of candidate chess
opening plans and proves existence. It supplies neither a complexity
lower bound nor an efficient procedure for selecting a successful
plan. [Paper](https://arxiv.org/abs/1911.06907).

The recent general strategy-transfer and capture-game classification
packages from the same project concern different abstract models.
This entry uses a specialized outcome-table law and a concrete
orthodox-chess application. Its seven compared declarations are
distinct from the earlier packages' targets.

## Scope of the search and proposed claim

The search included the phrases "strategy stealing chess pawn
opening", "chess Tutte strategy stealing Buchanan", "A chess
mathematics original contribution", "chess pawn strategy stealing
65536", "65536 39203 26333 pawn development", and variants of the
one-file double-push problem. Sources retrieved included the
author's account, the magazine contents index, the 2019 discussion,
Shannon's paper and Bodwin–Grossman.

No matching statement giving the general subset-menu quantifiers,
the bound (4^k + binom(2k,k))/2 for exactly these boards, or the
abstract irreflexive menu criterion was located. The bipartite
degree count and binomial identity themselves are elementary
combinatorics. The proposed contribution is their application
to this exact chess family, the multi-file strategy guarantee
against adaptive conforming opponents, the relative sharpness
and characterization, and the formal treatment of the rules.
The exact priority of these extensions is open. In particular,
a conclusive priority claim requires the unavailable 2015 article
and a broader specialist literature search.

Suggested wording for the record:

> Building on earlier partial strategy-stealing arguments in
> chess, we establish a general multi-file pawn-development
> theorem and a bound on Black-winning boards in the resulting
> opening family, with a full-history formalization in Lean.

## Orthodox rule conventions

The primary rule reference is the FIDE Laws of Chess taking
effect 1 January 2023, articles 3.7 (pawn moves and en passant),
3.8–3.9 (castling and check), 5.1.1 (checkmate), 5.2 (stalemate
and dead position), 9.2–9.3 (repetition and 50-move claims),
and 9.6 (automatic fivefold and 75-move draws). The proof uses
the formal rules from the pinned Formal Conjectures revision,
as presented in the self-contained Challenge. Resignation,
clocks and draw offers are outside the mathematical perfect-play model.
[FIDE rules](https://handbook.fide.com/chapter/E012023) ·
[Formal Conjectures issue](https://github.com/google-deepmind/formal-conjectures/issues/5154) ·
[Pinned source revision](https://github.com/google-deepmind/formal-conjectures/tree/a570f2e4e3d46b70799ce468c28a3bb333984a13).

A raw en passant target can differ between last-move orders.
No White pawn in the deployed family occupies rank five, so
the raw target cannot enable an en passant reply. Rank reflection
preserves the files and the kingside/queenside structure, with
the colors and turn exchanged. The clock is zero after a pawn
push. The reset theorems handle the effect of previous positions
on future claims and automatic outcomes. The dead-position
argument is a constructive witness of possible, cooperative
mate from every board in the family by completing the pawn
walls and then mating. The independent python-chess replay
checks board legality, clock and reflection but its insufficient
material test alone cannot characterize every FIDE dead position.

The full-history result is about the precise encoded rules.
The fixed eight-pawn menu restriction permits departures by an
unrestricted opponent. The lower bound concerns nonloss entries
and does not assert that 26,333 boards are draws. Sharpness is
proved for the abstract table law, with unknown chess realizability.
