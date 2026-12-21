module

public import ChessPerfectPlay.StrategyTransfer.Cooperation

@[expose] public section

/-! # Waiting off the main pawn track -/

namespace Chess.Transfer.Ranks
open Mirror

def hop (i : Bool) : Ply := if i then ⟨a3,b1,none⟩ else ⟨b1,a3,none⟩

variable {p : Position} {x : Pattern} {i : Bool}

theorem a_free (x : Pattern) : field doneP x a3 = none :=
  open_sq doneP x (f := 0) (i := 1) (by decide)

theorem b_knight (x : Pattern) : field doneP x b1 = some ⟨.white,.knight⟩ := rfl

theorem hop_effect (x : Pattern) (i : Bool) (s : Square) :
    (if s = (hop i).dst then some (Piece.mk .white .knight)
      else if s = (hop i).src then none else lead x i s) = lead x (!i) s := by
  cases i
  · rw [zero_lead,show (!false) = true from rfl,place]
    change (if s = a3 then _ else if s = b1 then _ else _) = _
    split_ifs <;> first | rfl | (subst s; contradiction)
  rw [place,show (!true) = false from rfl,zero_lead]
  change (if s = b1 then _ else if s = a3 then _ else _) = _
  by_cases b : s = b1
  · rw [ite_eq_left b,b,b_knight]
  by_cases a : s = a3
  · rw [ite_eq_right b,ite_eq_left a,a,a_free]
  simp [a,b]

theorem pause (k : Stage (lead x i) p) :
    IsLegalPly p (hop i) ∧ Stage (waiting x (!i)) (pos (applyPly p (hop i))) := by
  have src : p.board (hop i).src = some ⟨.white,.knight⟩ := by
    rw [k.army]
    cases i
    · rw [zero_lead]; exact b_knight _
    rw [place]
    rfl
  have dst : p.board (hop i).dst = none := by
    rw [k.army]
    cases i
    · rw [zero_lead]; exact a_free _
    rw [place]; rfl
  have effect : applyBoard p (hop i) = lead x (!i) := by
    funext s
    have castle : castleSide? ⟨.white,.knight⟩ (hop i) = none := rfl
    have ep : ¬ IsEnPassant p ⟨.white,.knight⟩ (hop i) := fun t ↦ by cases t.1
    simp only [applyBoard,src,castle,ep,false_and,ite_false,k.army]
    have h : movedPiece ⟨.white,.knight⟩ (hop i) = ⟨.white,.knight⟩ := by cases i <;> rfl
    rw [h]
    exact hop_effect _ _ _
  constructor
  · refine ⟨⟨_,src,k.turn.symm,?_,?_,?_,?_⟩,?_⟩
    · cases i <;> decide
    · simp [DestinationAllowed,dst]
    · cases i <;> simp [ValidPromotion,hop]
    · cases i <;> first | exact .inl ⟨rfl,rfl⟩
    rw [k.turn,effect]
    exact safe_front _ _
  have r := reset_stage k.turn k.rights src dst rfl (.inl rfl) effect
  rw [lead,board_board] at r
  exact r

end Chess.Transfer.Ranks
