module

public import ChessPerfectPlay.StrategyTransfer.PawnTheorem

@[expose] public section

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

end Chess.PawnDevelopment
