module

public import ChessPerfectPlay.StrategyTransfer.Hop
public import ChessPerfectPlay.StrategyTransfer.HelpMate

@[expose] public section

/-!
# All home pawn deployments are live

Use a private knight wait whenever one party finishes first. Switch
orientation at each move. This constructs a board-legal path to
mate, which is exactly what is needed to refute dead position.
-/

namespace Chess.Transfer.Ranks
open Mirror

variable {p : Position} {x y : Pattern} {i : Bool} {f : BoardIndex}

theorem clear (s : Square) (low : s.rank.val < 4) :
    waiting x i s = field x doneP s := by
  have a : s ≠ a6 := by rintro rfl; exact (by decide : ¬a6.rank.val < 4) low
  have b : s ≠ b8 := by rintro rfl; exact (by decide : ¬b8.rank.val < 4) low
  simp [waiting,coat,a,b]

theorem march (k : Stage (waiting x i) p) (h : x f < 2) :
    IsLegalPly p (move f (x f) 2) ∧
      Stage (lead (put x f 2) i) (pos (applyPly p (move f (x f) 2))) := by
  let m := move f (x f) 2
  have a : m.src.rank.val < 4 := by simp [m,move,coord]; omega
  have b : m.dst.rank.val < 4 := by change 3 < 4; decide
  have src : p.board m.src = some ⟨.white,.pawn⟩ := by rw [k.army,clear _ a]; exact row _ _ _
  have dst : p.board m.dst = none := by rw [k.army,clear _ b]; exact open_sq _ _ h.ne
  have ne : m.src ≠ m.dst := fun eq ↦ by rw [eq,dst] at src; contradiction
  have s' : (diagram x doneP).board m.src = some ⟨.white,.pawn⟩ := row _ _ _
  have straight (q : Position) : ¬IsEnPassant q ⟨.white,.pawn⟩ m := by
    rintro ⟨_,⟨e,_⟩,_⟩
    change Nat.dist f.val f.val = 1 at e
    simp at e
  have calcBoard (q : Position) (on : q.board m.src = some ⟨.white,.pawn⟩) (v : Square) :
      applyBoard q m v = if v = m.dst then some ⟨.white,.pawn⟩
        else if v = m.src then none else q.board v := by
    have c : castleSide? ⟨.white,.pawn⟩ m = none := rfl
    simp only [applyBoard,on,c,straight,false_and,ite_false]
    rfl
  have eq : applyBoard p m = waiting (put x f 2) i := by
    funext s
    by_cases l : s.rank.val < 4
    · rw [clear s l,←effect (fits x doneP) h]
      change applyBoard p m s = applyBoard (diagram x doneP) m s
      rw [calcBoard p src,calcBoard _ s',k.army,clear s l]
      rfl
    have u : s ≠ m.src := fun e ↦ l (e ▸ a)
    have v : s ≠ m.dst := fun e ↦ l (e ▸ b)
    have both : field (put x f 2) doneP s = field x doneP s := by
      have e := congrFun (effect (fits x doneP) h) s
      change applyBoard (diagram x doneP) m s = _ at e
      rw [calcBoard _ s',ite_eq_right v,ite_eq_right u] at e
      exact e.symm
    rw [calcBoard p src,ite_eq_right v,ite_eq_right u,k.army]
    unfold waiting coat
    rw [both]
  refine ⟨⟨⟨_,src,k.turn.symm,ne,?_,?_,?_⟩,?_⟩,
    reset_stage k.turn k.rights src dst rfl (.inr rfl) eq⟩
  · change DestinationAllowed p m
    simp [DestinationAllowed,dst]
  · simp [ValidPromotion,move,coord]
  · rcases advance (y := doneP) h with u|d
    · exact .inl ⟨rfl,dst,u.2.2⟩
    refine .inr (.inl ⟨rfl,dst,?_,d.2.2.2⟩)
    intro s e
    have lo : s.rank.val < 4 := by
      change OnOpenSegment m.src m.dst _ at e
      unfold OnOpenSegment StrictlyBetween at e
      rcases e with ⟨_,_,_,_⟩|⟨_,eq,_⟩|⟨_,_,_,_,_⟩
      · omega
      · rw [eq]; exact a
      omega
    rw [k.army,clear s lo]
    exact d.2.2.1 _ e
  rw [k.turn,eq]
  exact safe_back _ _

def rest (x : Pattern) := (Finset.univ.filter fun a ↦ x a ≠ 2).card

theorem drop (h : x f < 2) : rest (put x f 2) < rest x := by
  apply Finset.card_lt_card
  constructor
  · intro a m
    simp [put] at m
    simp [m]
  intro back
  have h' := back (show f ∈ Finset.univ.filter (fun a ↦ x a ≠ 2) by simp [h.ne])
  simp [put] at h'

theorem missing (diff : x ≠ doneP) : ∃ f, x f < 2 := by
  by_contra! no
  exact diff (by funext i; unfold doneP; have := no i; omega)

theorem waiting_live (k : Stage (waiting x i) p) : ¬IsDeadPosition p := by
  induction w : rest x using Nat.strongRecOn generalizing x i p with
  | ind n ih =>
    by_cases d : x = doneP
    · subst x; exact wait_live k
    obtain ⟨u,h⟩ := missing d
    obtain ⟨leg,next⟩ := march k h
    apply before_not_dead leg
    apply live_of_mirror
    obtain ⟨skip,again⟩ := pause next
    apply before_not_dead skip
    exact live_of_mirror (ih _ (w ▸ drop h) again rfl)

theorem alive (k : Fit x y p) : ¬IsDeadPosition p := by
  induction w : rest x + rest y using Nat.strongRecOn generalizing x y p with
  | ind n ih =>
    by_cases d : y = doneP
    · subst y; exact waiting_live (i := false) k.stage
    by_cases t : x = doneP
    · subst x
      have b : Stage (lead y false) p := by rw [zero_lead]; exact k.stage
      obtain ⟨leg,next⟩ := pause b
      exact before_not_dead leg (live_of_mirror (waiting_live next))
    obtain ⟨u,h⟩ := missing t
    obtain ⟨leg,next⟩ := step k h
    exact before_not_dead leg (live_of_mirror (ih _ (by have := drop h; omega) next rfl))

end Chess.Transfer.Ranks
