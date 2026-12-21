module

public import ChessPerfectPlay.StrategyTransfer.Pawns

@[expose] public section

/-!
# Arbitrarily interleaved file orders

Each list contains every chosen file once. White and Black may
use different orders. Following a prescribed list governs only
the opening, using the original optimal policy afterwards.
-/

namespace Chess.Transfer.Ranks

open Finset Mirror Prefix
universe u
variable {ι : Type u} [DecidableEq ι] {f : ι ↪ BoardIndex}
variable {X Y U V : Finset ι} {a b : ι} {g : Game} {xs ys : List ι}

def push (f : ι ↪ BoardIndex) (X : Finset ι) (a : ι) := move (f a) 0 (lengthOf X a)

theorem advance_once {y : Pattern} {p : Position} (k : Fit (layout f U X) y p) (h : a ∉ U) :
    IsLegalPly p (push f X a) ∧
      Fit y (layout f (insert a U) X) (pos (applyPly p (push f X a))) := by
  have z : layout f U X (f a) = 0 := by simp [h]
  have lt : layout f U X (f a) < lengthOf X a := by
    rw [z,lengthOf]; split <;> decide
  have t := step k lt
  rw [z,more] at t
  exact t

theorem round (k : Fit (layout f U X) (layout f V Y) g.current)
    (ha : a ∉ U) (hb : b ∉ V) :
    IsLegalPly g.current (push f X a) ∧
    IsLegalPly (g.play (push f X a)).current (mv (push f Y b)) ∧
    Fit (layout f (insert a U) X) (layout f (insert b V) Y)
      (((g.play (push f X a)).play (mv (push f Y b))).current) := by
  have h := advance_once k ha
  obtain ⟨l,q⟩ := advance_once h.2 hb
  rw [←Mirror.next,Mirror.pos_pos] at q
  refine ⟨h.1,?_,q⟩
  rw [←Mirror.legal,Mirror.mv_mv]
  exact l

def line (f : ι ↪ BoardIndex) (X Y : Finset ι) : List ι → List ι → List Ply
  | a :: s, b :: t => push f X a :: mv (push f Y b) :: line f X Y s t
  | _, _ => []

theorem time (e : xs.length = ys.length) :
    (line f X Y xs ys).length = 2 * xs.length := by
  induction xs generalizing ys with
  | nil => simp [line]
  | cons a s ih =>
    cases ys with
    | nil => simp at e
    | cons b t =>
      have eq : s.length = t.length := Nat.succ.inj e
      simp only [line,List.length_cons,ih eq]
      omega

theorem follows (k : Fit (layout f U X) (layout f V Y) g.current)
    (sx : xs.Nodup) (sy : ys.Nodup) (hx : ∀ a ∈ xs, a ∉ U) (hy : ∀ b ∈ ys, b ∉ V)
    (e : xs.length = ys.length) :
    Line.valid g.current (line f X Y xs ys) ∧
    Fit (layout f (U ∪ xs.toFinset) X) (layout f (V ∪ ys.toFinset) Y)
      (Line.run g (line f X Y xs ys)).current := by
  induction xs generalizing ys g U V with
  | nil =>
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero e.symm
    simp [line,k,Line.valid]
  | cons a s ih =>
    cases ys with
    | nil => simp at e
    | cons b t =>
      obtain ⟨l,m,h⟩ := round k (hx a (by simp)) (hy b (by simp))
      obtain ⟨na,ns⟩ := List.nodup_cons.mp sx
      obtain ⟨nb,nt⟩ := List.nodup_cons.mp sy
      have u : ∀ i ∈ s, i ∉ insert a U := by
        intro i d bad
        rcases mem_insert.mp bad with rfl|j
        · exact na d
        exact hx i (by simp [d]) j
      have v : ∀ i ∈ t, i ∉ insert b V := by
        intro i d bad
        rcases mem_insert.mp bad with rfl|j
        · exact nb d
        exact hy i (by simp [d]) j
      obtain ⟨leg,endgame⟩ := ih h ns nt u v (Nat.succ.inj e)
      rw [line,Line.valid_cons,Line.valid_cons,Line.run_cons,Line.run_cons]
      refine ⟨⟨l,m,leg⟩,?_⟩
      simpa [insert_union,union_insert] using endgame

variable [Fintype ι]
structure Order (xs : List ι) : Prop where
  nodup : xs.Nodup
  all : xs.toFinset = univ

theorem ordered : Order (univ : Finset ι).toList :=
  ⟨nodup_toList _,toList_toFinset _⟩

theorem Order.size (h : Order xs) : xs.length = Fintype.card ι := by
  rw [←List.toFinset_card_of_nodup h.nodup,h.all,card_univ]

theorem travel (hx : Order xs) (hy : Order ys) :
    Line.valid initialPosition (line f X Y xs ys) ∧
    Fit (army f X) (army f Y) (Line.run .initial (line f X Y xs ys)).current := by
  have empty (Z : Finset ι) : layout f ∅ Z = home := by funext j; simp [layout,home]
  have h : Fit (layout f ∅ X) (layout f ∅ Y) Game.initial.current := by
    rw [empty,empty]
    exact starts
  have r := follows h hx.nodup hy.nodup (by simp) (by simp) (hx.size.trans hy.size.symm)
  rw [hx.all,hy.all,empty_union] at r
  exact r

theorem short (hx : Order xs) (hy : Order ys) :
    (Line.run .initial (line f X Y xs ys)).previous.length ≤ 16 := by
  have k : Fintype.card ι ≤ 8 := Fintype.card_le_of_injective f f.injective
  rw [Line.length,time (hx.size.trans hy.size.symm),hx.size]
  change 0 + _ ≤ _
  omega

theorem realized (hx : Order xs) (hy : Order ys) {c : Color} :
    win f c X Y ↔ Reachable (Line.run .initial (line f X Y xs ys)) ∧
      WinsFrom c (Line.run .initial (line f X Y xs ys)) := by
  obtain ⟨ok,k⟩ := travel (X := X) (Y := Y) (f := f) hx hy
  rw [win,table,←k.score]
  constructor
  · intro t
    have r := Line.reachable .initial ok (short hx hy) t.not_dead
    exact ⟨r,(wins_after_reset r k.zero).mpr t⟩
  exact fun ⟨r,h⟩ ↦ (wins_after_reset r k.zero).mp h

end Chess.Transfer.Ranks
