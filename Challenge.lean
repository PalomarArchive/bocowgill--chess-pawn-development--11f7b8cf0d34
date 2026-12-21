/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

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
-/

namespace Chess

/-- The two players in a game of chess. -/
inductive Color
  | white
  | black
  deriving DecidableEq

/-- The opponent of a player. -/
def Color.other : Color → Color
  | .white => .black
  | .black => .white

/-- The six kinds of chess piece. -/
inductive PieceKind
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq

/-- A chess piece has a color and a kind. -/
structure Piece where
  color : Color
  kind : PieceKind
  deriving DecidableEq

/-- A file or rank on an $8 \times 8$ chessboard. -/
abbrev BoardIndex := Fin 8

/-- A square on an $8 \times 8$ chessboard. -/
structure Square where
  file : BoardIndex
  rank : BoardIndex
  deriving DecidableEq, Fintype

/-- A chessboard records the optional piece on every square. -/
abbrev Board := Square → Option Piece

/-- The two sides on which a player can castle. -/
inductive CastleSide
  | kingside
  | queenside
  deriving DecidableEq

/-- The castling rights that have not been lost during play. -/
structure CastlingRights where
  whiteKingside : Bool
  whiteQueenside : Bool
  blackKingside : Bool
  blackQueenside : Bool
  deriving DecidableEq

namespace CastlingRights

/-- Initially both players may castle on either side. -/
def initial : CastlingRights := ⟨true, true, true, true⟩

/-- Whether the specified castling right is present. -/
def has (rights : CastlingRights) : Color → CastleSide → Bool
  | .white, .kingside => rights.whiteKingside
  | .white, .queenside => rights.whiteQueenside
  | .black, .kingside => rights.blackKingside
  | .black, .queenside => rights.blackQueenside

/-- Remove the kingside castling right of one player. -/
def removeKingside (rights : CastlingRights) : Color → CastlingRights
  | .white => { rights with whiteKingside := false }
  | .black => { rights with blackKingside := false }

/-- Remove the queenside castling right of one player. -/
def removeQueenside (rights : CastlingRights) : Color → CastlingRights
  | .white => { rights with whiteQueenside := false }
  | .black => { rights with blackQueenside := false }

/-- Remove both castling rights of one player. -/
def removeBoth (rights : CastlingRights) (color : Color) : CastlingRights :=
  (rights.removeKingside color).removeQueenside color

end CastlingRights

/-- A requested half-move, including the requested promotion piece when applicable. -/
structure Ply where
  src : Square
  dst : Square
  promotion : Option PieceKind := none
  deriving DecidableEq

/-- The information needed to determine legal moves from a chess position. -/
structure Position where
  board : Board
  turn : Color
  castlingRights : CastlingRights
  enPassantTarget : Option Square
  halfmoveClock : ℕ

/-- The distance between the files of two squares. -/
def fileDistance (a b : Square) : ℕ := Nat.dist a.file b.file

/-- The distance between the ranks of two squares. -/
def rankDistance (a b : Square) : ℕ := Nat.dist a.rank b.rank

/-- Whether $x$ lies strictly between $a$ and $b$. -/
def StrictlyBetween (a b x : ℕ) : Prop :=
  min a b < x ∧ x < max a b

/-- Whether a square lies strictly inside the straight segment between two other squares. -/
def OnOpenSegment (src dst square : Square) : Prop :=
  (src.file = dst.file ∧ square.file = src.file ∧
      StrictlyBetween src.rank dst.rank square.rank) ∨
    (src.rank = dst.rank ∧ square.rank = src.rank ∧
      StrictlyBetween src.file dst.file square.file) ∨
    (fileDistance src dst = rankDistance src dst ∧
      fileDistance src square = rankDistance src square ∧
      StrictlyBetween src.file dst.file square.file ∧
      StrictlyBetween src.rank dst.rank square.rank)

/-- Whether every square strictly between `src` and `dst` is empty. -/
def PathClear (board : Board) (src dst : Square) : Prop :=
  ∀ square, OnOpenSegment src dst square → board square = none

/-- Whether a pawn of `color` attacks `dst` from `src`. -/
def PawnAttacks (color : Color) (src dst : Square) : Prop :=
  fileDistance src dst = 1 ∧
    match color with
    | .white => src.rank.val + 1 = dst.rank.val
    | .black => dst.rank.val + 1 = src.rank.val

/-- Whether a piece attacks a square, without regard to whether moving it would expose its king. -/
def PieceAttacks (board : Board) (piece : Piece) (src dst : Square) : Prop :=
  match piece.kind with
  | .pawn => PawnAttacks piece.color src dst
  | .knight =>
      (fileDistance src dst = 1 ∧ rankDistance src dst = 2) ∨
        (fileDistance src dst = 2 ∧ rankDistance src dst = 1)
  | .bishop =>
      src ≠ dst ∧ fileDistance src dst = rankDistance src dst ∧ PathClear board src dst
  | .rook =>
      src ≠ dst ∧ (src.file = dst.file ∨ src.rank = dst.rank) ∧ PathClear board src dst
  | .queen =>
      src ≠ dst ∧
        (src.file = dst.file ∨ src.rank = dst.rank ∨
          fileDistance src dst = rankDistance src dst) ∧
        PathClear board src dst
  | .king =>
      src ≠ dst ∧ fileDistance src dst ≤ 1 ∧ rankDistance src dst ≤ 1

/-- Whether `square` is attacked by a piece of `color`. -/
def IsAttackedBy (board : Board) (color : Color) (square : Square) : Prop :=
  ∃ src piece, board src = some piece ∧ piece.color = color ∧
    PieceAttacks board piece src square

/-- Whether the king of `color` is in check. -/
def InCheck (board : Board) (color : Color) : Prop :=
  ∃ square, board square = some ⟨color, .king⟩ ∧ IsAttackedBy board color.other square

/-- The initial square of a king. -/
def kingHome : Color → Square
  | .white => ⟨4, 0⟩
  | .black => ⟨4, 7⟩

/-- The initial square of a rook used for castling. -/
def rookHome : Color → CastleSide → Square
  | .white, .kingside => ⟨7, 0⟩
  | .white, .queenside => ⟨0, 0⟩
  | .black, .kingside => ⟨7, 7⟩
  | .black, .queenside => ⟨0, 7⟩

/-- The king's destination when castling. -/
def castleKingDestination : Color → CastleSide → Square
  | .white, .kingside => ⟨6, 0⟩
  | .white, .queenside => ⟨2, 0⟩
  | .black, .kingside => ⟨6, 7⟩
  | .black, .queenside => ⟨2, 7⟩

/-- The square crossed by the king when castling. -/
def castleKingTransit : Color → CastleSide → Square
  | .white, .kingside => ⟨5, 0⟩
  | .white, .queenside => ⟨3, 0⟩
  | .black, .kingside => ⟨5, 7⟩
  | .black, .queenside => ⟨3, 7⟩

/-- The rook's destination when castling. -/
def castleRookDestination : Color → CastleSide → Square
  | .white, .kingside => ⟨5, 0⟩
  | .white, .queenside => ⟨3, 0⟩
  | .black, .kingside => ⟨5, 7⟩
  | .black, .queenside => ⟨3, 7⟩

/-- Detect a castling-shaped king ply. -/
def castleSide? (piece : Piece) (ply : Ply) : Option CastleSide :=
  if piece.kind ≠ .king then
    none
  else if ply.src = kingHome piece.color ∧
      ply.dst = castleKingDestination piece.color .kingside then
    some .kingside
  else if ply.src = kingHome piece.color ∧
      ply.dst = castleKingDestination piece.color .queenside then
    some .queenside
  else
    none

/-- The square occupied by the pawn captured en passant. -/
def enPassantCapturedSquare (ply : Ply) : Square := ⟨ply.dst.file, ply.src.rank⟩

/-- Whether a ply has the board shape of an en-passant capture. -/
def IsEnPassant (position : Position) (piece : Piece) (ply : Ply) : Prop :=
  piece.kind = .pawn ∧ PawnAttacks piece.color ply.src ply.dst ∧
    position.enPassantTarget = some ply.dst ∧ position.board ply.dst = none ∧
    position.board (enPassantCapturedSquare ply) = some ⟨piece.color.other, .pawn⟩

/-- Whether a pawn makes a one-square non-capturing move. -/
def IsPawnAdvance (board : Board) (color : Color) (src dst : Square) : Prop :=
  src.file = dst.file ∧ board dst = none ∧
    match color with
    | .white => src.rank.val + 1 = dst.rank.val
    | .black => dst.rank.val + 1 = src.rank.val

/-- Whether a pawn makes its initial two-square non-capturing move. -/
def IsPawnDoubleAdvance (board : Board) (color : Color) (src dst : Square) : Prop :=
  src.file = dst.file ∧ board dst = none ∧ PathClear board src dst ∧
    match color with
    | .white => src.rank = 1 ∧ dst.rank = 3
    | .black => src.rank = 6 ∧ dst.rank = 4

/-- Whether a pawn makes an ordinary capture. -/
def IsPawnCapture (board : Board) (piece : Piece) (src dst : Square) : Prop :=
  PawnAttacks piece.color src dst ∧
    ∃ captured, board dst = some captured ∧ captured.color = piece.color.other ∧
      captured.kind ≠ .king

section

attribute [local instance] Classical.propDecidable

/-- Whether the requested promotion is exactly the one required by this ply. -/
noncomputable def ValidPromotion (piece : Piece) (ply : Ply) : Prop :=
  let reachesLastRank :=
    piece.kind = .pawn ∧
      match piece.color with
      | .white => ply.dst.rank = 7
      | .black => ply.dst.rank = 0
  if reachesLastRank then
    ∃ kind, ply.promotion = some kind ∧ kind ≠ .king ∧ kind ≠ .pawn
  else
    ply.promotion = none

end

/-- Whether the destination is empty or occupied by a non-king opponent piece. -/
def DestinationAllowed (position : Position) (ply : Ply) : Prop :=
  match position.board ply.dst with
  | none => True
  | some piece => piece.color = position.turn.other ∧ piece.kind ≠ .king

/-- Whether a king ply is castling legally except for safety on its destination square. -/
def IsCastling (position : Position) (piece : Piece) (ply : Ply) : Prop :=
  ∃ side,
    piece = ⟨position.turn, .king⟩ ∧
      ply.src = kingHome position.turn ∧
      ply.dst = castleKingDestination position.turn side ∧
      position.castlingRights.has position.turn side = true ∧
      position.board (rookHome position.turn side) = some ⟨position.turn, .rook⟩ ∧
      PathClear position.board ply.src (rookHome position.turn side) ∧
      ¬IsAttackedBy position.board position.turn.other ply.src ∧
      ¬IsAttackedBy position.board position.turn.other (castleKingTransit position.turn side)

/-- Whether a piece has a movement pattern permitted by its kind. -/
def PieceMovement (position : Position) (piece : Piece) (ply : Ply) : Prop :=
  match piece.kind with
  | .pawn =>
      IsPawnAdvance position.board piece.color ply.src ply.dst ∨
        IsPawnDoubleAdvance position.board piece.color ply.src ply.dst ∨
        IsPawnCapture position.board piece ply.src ply.dst ∨
        IsEnPassant position piece ply
  | .knight =>
      (fileDistance ply.src ply.dst = 1 ∧ rankDistance ply.src ply.dst = 2) ∨
        (fileDistance ply.src ply.dst = 2 ∧ rankDistance ply.src ply.dst = 1)
  | .bishop =>
      fileDistance ply.src ply.dst = rankDistance ply.src ply.dst ∧
        PathClear position.board ply.src ply.dst
  | .rook =>
      (ply.src.file = ply.dst.file ∨ ply.src.rank = ply.dst.rank) ∧
        PathClear position.board ply.src ply.dst
  | .queen =>
      (ply.src.file = ply.dst.file ∨ ply.src.rank = ply.dst.rank ∨
          fileDistance ply.src ply.dst = rankDistance ply.src ply.dst) ∧
        PathClear position.board ply.src ply.dst
  | .king =>
      (fileDistance ply.src ply.dst ≤ 1 ∧ rankDistance ply.src ply.dst ≤ 1) ∨
        IsCastling position piece ply

/-- Whether a requested ply obeys all rules except the moving player's final king safety. -/
def IsPseudoLegal (position : Position) (ply : Ply) : Prop :=
  ∃ piece,
    position.board ply.src = some piece ∧ piece.color = position.turn ∧
      ply.src ≠ ply.dst ∧ DestinationAllowed position ply ∧
      ValidPromotion piece ply ∧ PieceMovement position piece ply

/-- The piece obtained after applying a requested promotion. -/
def movedPiece (piece : Piece) (ply : Ply) : Piece :=
  match ply.promotion with
  | some kind => ⟨piece.color, kind⟩
  | none => piece

section

attribute [local instance] Classical.propDecidable

/-- Apply the board effect of a ply. Validation is kept separate. -/
noncomputable def applyBoard (position : Position) (ply : Ply) : Board :=
  match position.board ply.src with
  | none => position.board
  | some piece => fun square =>
      if square = ply.dst then
        some (movedPiece piece ply)
      else if square = ply.src then
        none
      else
        match castleSide? piece ply with
        | some side =>
            if square = castleRookDestination piece.color side then
              some ⟨piece.color, .rook⟩
            else if square = rookHome piece.color side then
              none
            else
              position.board square
        | none =>
            if IsEnPassant position piece ply ∧ square = enPassantCapturedSquare ply then
              none
            else
              position.board square

end

/-- Whether a ply is legal in the given position. -/
def IsLegalPly (position : Position) (ply : Ply) : Prop :=
  IsPseudoLegal position ply ∧ ¬InCheck (applyBoard position ply) position.turn

/-- Remove the castling right associated with a rook's home square. -/
def removeRookRightAt
    (rights : CastlingRights) (color : Color) (square : Square) : CastlingRights :=
  if square = rookHome color .kingside then
    rights.removeKingside color
  else if square = rookHome color .queenside then
    rights.removeQueenside color
  else
    rights

/-- Update castling rights after a ply. -/
def nextCastlingRights (position : Position) (ply : Ply) : CastlingRights :=
  match position.board ply.src with
  | none => position.castlingRights
  | some piece =>
      let afterMove :=
        if piece.kind = .king then
          position.castlingRights.removeBoth piece.color
        else if piece.kind = .rook then
          removeRookRightAt position.castlingRights piece.color ply.src
        else
          position.castlingRights
      match position.board ply.dst with
      | some captured =>
          if captured.kind = .rook then removeRookRightAt afterMove captured.color ply.dst
          else afterMove
      | none => afterMove

section

attribute [local instance] Classical.propDecidable

/-- The en-passant target created by a double pawn advance, if any. -/
noncomputable def nextEnPassantTarget (position : Position) (ply : Ply) : Option Square :=
  match position.board ply.src with
  | some piece =>
      if piece.kind = .pawn ∧
          IsPawnDoubleAdvance position.board piece.color ply.src ply.dst then
        match piece.color with
        | .white => some ⟨ply.src.file, 2⟩
        | .black => some ⟨ply.src.file, 5⟩
      else
        none
  | none => none

end

/-- Whether the ply captures a piece. -/
def IsCapture (position : Position) (ply : Ply) : Prop :=
  position.board ply.dst ≠ none ∨
    ∃ piece, position.board ply.src = some piece ∧ IsEnPassant position piece ply

section

attribute [local instance] Classical.propDecidable

/-- Apply a ply to a position, including all historical position data. -/
noncomputable def applyPly (position : Position) (ply : Ply) : Position :=
  let isPawn := ∃ piece, position.board ply.src = some piece ∧ piece.kind = .pawn
  { board := applyBoard position ply
    turn := position.turn.other
    castlingRights := nextCastlingRights position ply
    enPassantTarget := nextEnPassantTarget position ply
    halfmoveClock := if isPawn ∨ IsCapture position ply then 0 else position.halfmoveClock + 1 }

end

/-- The back-rank piece on a given file in the initial position. -/
def initialBackRankPiece (color : Color) (file : BoardIndex) : Piece :=
  ⟨color, match file with
    | 0 | 7 => .rook
    | 1 | 6 => .knight
    | 2 | 5 => .bishop
    | 3 => .queen
    | _ => .king⟩

/-- The standard initial chessboard. -/
def initialBoard : Board := fun square =>
  match square.rank with
  | 0 => some (initialBackRankPiece .white square.file)
  | 1 => some ⟨.white, .pawn⟩
  | 6 => some ⟨.black, .pawn⟩
  | 7 => some (initialBackRankPiece .black square.file)
  | _ => none

/-- The standard initial chess position. -/
def initialPosition : Position :=
  { board := initialBoard
    turn := .white
    castlingRights := .initial
    enPassantTarget := none
    halfmoveClock := 0 }

/-- Whether the side to move has a legal ply. -/
def HasLegalPly (position : Position) : Prop :=
  ∃ ply, IsLegalPly position ply

/-- Whether the side to move is checkmated. -/
def IsCheckmate (position : Position) : Prop :=
  InCheck position.board position.turn ∧ ¬HasLegalPly position

/-- Whether the side to move is stalemated. -/
def IsStalemate (position : Position) : Prop :=
  ¬InCheck position.board position.turn ∧ ¬HasLegalPly position

/-- One legal ply relates a position to its successor. -/
def Position.Next (source target : Position) : Prop :=
  ∃ ply, IsLegalPly source ply ∧ target = applyPly source ply

/-- A dead position is one from which no legal continuation can end in checkmate. -/
def IsDeadPosition (position : Position) : Prop :=
  ∀ target, Relation.ReflTransGen Position.Next position target → ¬IsCheckmate target

/-- Two positions are the same for the purposes of the FIDE repetition rules. -/
def SamePosition (first second : Position) : Prop :=
  (∀ square, first.board square = second.board square) ∧
    first.turn = second.turn ∧ first.castlingRights = second.castlingRights ∧
    ∀ ply,
      (IsLegalPly first ply ∧ ∃ piece, first.board ply.src = some piece ∧
          IsEnPassant first piece ply) ↔
        (IsLegalPly second ply ∧ ∃ piece, second.board ply.src = some piece ∧
          IsEnPassant second piece ply)

/-- A played position together with all earlier positions, newest first. -/
structure Game where
  current : Position
  previous : List Position

namespace Game

/-- A game at the standard initial position. -/
def initial : Game := ⟨initialPosition, []⟩

/-- All positions that have occurred in a game, newest first. -/
def positions (game : Game) : List Position := game.current :: game.previous

/-- Extend a played game by one ply. -/
noncomputable def play (game : Game) (ply : Ply) : Game :=
  ⟨applyPly game.current ply, game.current :: game.previous⟩

/-- Whether the current position has occurred at least `n` times. -/
def RepeatedAtLeast (n : ℕ) (game : Game) : Prop :=
  ∃ indices : Fin n → Fin game.positions.length,
    Function.Injective indices ∧
      ∀ i, SamePosition (game.positions.get (indices i)) game.current

end Game

/-- A player may claim a draw when the current or announced next position is a third occurrence. -/
def CanClaimThreefold (game : Game) : Prop :=
  game.RepeatedAtLeast 3 ∨
    ∃ ply, IsLegalPly game.current ply ∧ (game.play ply).RepeatedAtLeast 3

/-- A player may claim a draw when the current or announced next ply reaches 100 half-moves. -/
def CanClaimFiftyMove (game : Game) : Prop :=
  100 ≤ game.current.halfmoveClock ∨
    ∃ ply, IsLegalPly game.current ply ∧ 100 ≤ (applyPly game.current ply).halfmoveClock

/-- Whether the side to move may claim a draw under a claim-based FIDE rule. -/
def CanClaimDraw (game : Game) : Prop :=
  CanClaimThreefold game ∨ CanClaimFiftyMove game

/-- The possible game-theoretic outcomes of chess. -/
inductive Outcome
  | win (color : Color)
  | draw
  deriving DecidableEq

/-- An outcome imposed by the board, history, or an automatic FIDE draw rule. -/
inductive AutomaticOutcome (game : Game) : Outcome → Prop
  | checkmate (h : IsCheckmate game.current) : AutomaticOutcome game (.win game.current.turn.other)
  | stalemate (h : IsStalemate game.current) : AutomaticOutcome game .draw
  | deadPosition (h : IsDeadPosition game.current) : AutomaticOutcome game .draw
  | fivefoldRepetition (hCheckmate : ¬IsCheckmate game.current)
      (h : game.RepeatedAtLeast 5) : AutomaticOutcome game .draw
  | seventyFiveMoveRule (hCheckmate : ¬IsCheckmate game.current)
      (h : 150 ≤ game.current.halfmoveClock) : AutomaticOutcome game .draw

/-- A choice available to the player whose turn it is. -/
inductive Action
  | play (ply : Ply)
  | claimDraw
  deriving DecidableEq

/-- Whether an action is available in a nonterminal played game. -/
def IsLegalAction (game : Game) : Action → Prop
  | .play ply => (¬∃ outcome, AutomaticOutcome game outcome) ∧ IsLegalPly game.current ply
  | .claimDraw => (¬∃ outcome, AutomaticOutcome game outcome) ∧ CanClaimDraw game

/-- Games reachable from the initial game without moving after an automatic result. -/
inductive Reachable : Game → Prop
  | initial : Reachable .initial
  | play {game : Game} {ply : Ply} (hReachable : Reachable game)
      (hLegal : IsLegalAction game (.play ply)) : Reachable (game.play ply)

/-- A pure strategy selects an action from every played game. -/
abbrev Strategy := Game → Action

/-- A strategy always selects a legal action when its player must act in a reachable game. -/
def IsLegalStrategy (color : Color) (strategy : Strategy) : Prop :=
  ∀ game, Reachable game → game.current.turn = color →
    (¬∃ outcome, AutomaticOutcome game outcome) → IsLegalAction game (strategy game)

/-- Select the strategy of the player whose turn it is. -/
def selectedAction (white black : Strategy) (game : Game) : Action :=
  match game.current.turn with
  | .white => white game
  | .black => black game

/-- The finite result produced by a pair of strategies. -/
inductive ResultsIn (white black : Strategy) : Game → Outcome → Prop
  | automatic {game : Game} {outcome : Outcome} (h : AutomaticOutcome game outcome) :
      ResultsIn white black game outcome
  | claimDraw {game : Game}
      (hSelected : selectedAction white black game = .claimDraw)
      (hLegal : IsLegalAction game .claimDraw) : ResultsIn white black game .draw
  | play {game : Game} {outcome : Outcome} {ply : Ply}
      (hSelected : selectedAction white black game = .play ply)
      (hLegal : IsLegalAction game (.play ply))
      (hNext : ResultsIn white black (game.play ply) outcome) :
      ResultsIn white black game outcome

def seat (c : Color) (w b : Strategy) : Strategy :=
  Color.casesOn c w b

def WinsFrom (c : Color) (g : Game) : Prop :=
  ∃ s, IsLegalStrategy c s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat c w b = s → ResultsIn w b g (.win c)

def AvoidsFrom (d : Color) (g : Game) : Prop :=
  ∃ s, IsLegalStrategy d s ∧ ∀ w b, IsLegalStrategy .white w → IsLegalStrategy .black b →
    seat d w b = s → ∃ o, ResultsIn w b g o ∧ o ≠ .win d.other

end Chess

namespace StrategyTransfer.Matrix
open Finset
universe u

section
variable {X : Type u}

structure Law (step A B : X → X → Prop) : Prop where
  disjoint : ∀ {x y}, A x y → B x y → False
  forward : ∀ {x y z}, step x z → B x y → A y z
  back : ∀ {x y z}, step x z → B y z → A x y

def Cone (step : X → X → Prop) (menu : X → Prop) :=
  ∃ x, ∀ z, menu z → step x z

def Secured (step : X → X → Prop) (menu : X → Prop) :=
  ∀ A B, Law step A B → ∃ x, ∀ y, menu y → ¬B x y

end

section
variable {ι : Type u} [DecidableEq ι]

def raise (x z : Finset ι) := ∃ i ∉ x, z = insert i x

end

abbrev Cell (ι : Type u) := Finset ι × Finset ι

section
open Classical
variable {ι : Type u} [Fintype ι]

noncomputable def region (P : Cell ι → Prop) := univ.filter P

variable [DecidableEq ι]

noncomputable def count (B : Finset ι → Finset ι → Prop) :=
  #(region (ι := ι) (fun p ↦ B p.1 p.2))

end
end StrategyTransfer.Matrix

namespace Chess.PawnDevelopment

open Finset
open StrategyTransfer.Matrix

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

def index (n : Nat) : BoardIndex := ⟨n % 8, Nat.mod_lt n (Nat.succ_pos 7)⟩

/-- A direct description of the first pawn advance, in zero-based coordinates. -/
def whitePush (f : ι ↪ BoardIndex) (X : Finset ι) (a : ι) : Ply :=
  ⟨⟨f a, index 1⟩, ⟨f a, index (if a ∈ X then 3 else 2)⟩, none⟩

def blackPush (f : ι ↪ BoardIndex) (Y : Finset ι) (a : ι) : Ply :=
  ⟨⟨f a, index 6⟩, ⟨f a, index (if a ∈ Y then 4 else 5)⟩, none⟩

def deployment (f : ι ↪ BoardIndex) (X Y : Finset ι) (xs ys : List ι) : List Ply :=
  (xs.zip ys).flatMap fun p ↦ [whitePush f X p.1, blackPush f Y p.2]

noncomputable def game (f : ι ↪ BoardIndex) (xs ys : List ι) (X Y : Finset ι) : Game :=
  (deployment f X Y xs ys).foldl Game.play Game.initial

def Order (xs : List ι) : Prop := xs.Nodup ∧ xs.toFinset = univ

/-- Every prescribed move must really occur, and be legal at that history. -/
def follows (w b : Strategy) (g : Game) (ms : List Ply) : Prop :=
  List.rec (motive := fun _ ↦ Game → Prop) (fun _ ↦ True)
    (fun m _ rest h ↦ selectedAction w b h = .play m ∧ IsLegalPly h.current m ∧ rest (h.play m))
    ms g

def prescribes (f : ι ↪ BoardIndex) (X : Finset ι) (xs : List ι) (w : Strategy) : Prop :=
  ∀ g m, g.current.turn = .white →
    (deployment f X X xs xs)[g.previous.length]? = some m →
    IsLegalPly g.current m → w g = .play m

def opponent (f : ι ↪ BoardIndex) (X U : Finset ι) (xs : List ι) (w b : Strategy) : Prop :=
  ∃ Y, raise U Y ∧ ∃ ys, Order ys ∧ follows w b Game.initial (deployment f X Y xs ys)

/-- One legal White strategy per order; each permitted opponent deployment
is realizable by a legal opponent; all legal opponents following the menu
yield the specified outcome condition. -/
def Protected (f : ι ↪ BoardIndex) (X U : Finset ι) (pay : Outcome → Prop) : Prop :=
  ∀ xs, Order xs → ∃ w, IsLegalStrategy .white w ∧ prescribes f X xs w ∧
    (∀ Y, raise U Y → ∀ ys, Order ys → ∃ b, IsLegalStrategy .black b ∧
      follows w b Game.initial (deployment f X Y xs ys)) ∧
    (∃ b, IsLegalStrategy .black b ∧ opponent f X U xs w b) ∧
    ∀ b, IsLegalStrategy .black b → opponent f X U xs w b →
      ∃ o, ResultsIn w b Game.initial o ∧ pay o

theorem reachable_boards (f : ι ↪ BoardIndex) (xs ys : List ι)
    (hx : Order xs) (hy : Order ys) :
    (∀ X Y, Reachable (game f xs ys X Y) ∧
      (game f xs ys X Y).current.turn = .white ∧
      (game f xs ys X Y).current.halfmoveClock = 0) ∧
    Function.Injective (fun p : Finset ι × Finset ι ↦ (game f xs ys p.1 p.2).current.board) := by
  sorry

theorem menu_dichotomy (f : ι ↪ BoardIndex) (U : Finset ι) (hU : U ≠ univ) :
    Protected f U U (fun o ↦ o ≠ .win .black) ∨
      ∃ X, raise U X ∧ Protected f X U (fun o ↦ o = .win .white) := by
  sorry

theorem eight_pawn_policy :
    ∃ X : Finset BoardIndex, (X = ∅ ∨ X.card = 1) ∧
      Protected (Function.Embedding.refl BoardIndex) X ∅ (fun o ↦ o ≠ .win .black) := by
  sorry

theorem general_count (f : ι ↪ BoardIndex) (xs ys : List ι)
    (hx : Order xs) (hy : Order ys) :
    2 * count (fun X Y ↦ WinsFrom .black (game f xs ys X Y)) ≤
      4 ^ Fintype.card ι + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  sorry

theorem full_nonloss_count (xs ys : List BoardIndex) (hx : Order xs) (hy : Order ys) :
    count (fun X Y ↦ WinsFrom .black (game (Function.Embedding.refl BoardIndex) xs ys X Y)) ≤ 39203 ∧
    26333 ≤ count (fun X Y ↦ AvoidsFrom .white (game (Function.Embedding.refl BoardIndex) xs ys X Y)) := by
  sorry

theorem abstract_ceiling_sharp (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ A B : Finset ι → Finset ι → Prop, Law raise A B ∧
      2 * count B = 4^(Fintype.card ι) + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  sorry

theorem abstract_menu_characterization {T : Type u} (step : T → T → Prop)
    (menu : T → Prop) (irrefl : ∀ x, ¬step x x) :
    Secured step menu ↔ Cone step menu := by
  sorry

end Chess.PawnDevelopment
