module

public import ChessPerfectPlay.StrategyTransfer.FileMenu
public import ChessPerfectPlay.StrategyTransfer.JoinMiddle

@[expose] public section

/-!
# The full-history theorem on opening diagrams

For any selection of files and any two orders on them, all the
prefixes are reachable. Repetition, draw claims, the clock and
dead position are handled by the original rules. Every subset of
long pushes determines a distinct deployed army. We count different
boards, not possible file orders.
-/

namespace Chess.Transfer.Ranks
open StrategyTransfer.Matrix
universe u
variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {f : ι ↪ BoardIndex} {X Y : Finset ι} {xs ys : List ι}

def entry (f : ι ↪ BoardIndex) (xs ys : List ι) (X Y : Finset ι) :=
  Line.run .initial (line f X Y xs ys)

theorem reachable (hx : Order xs) (hy : Order ys) :
    Reachable (entry f xs ys X Y) := by
  obtain ⟨leg,k⟩ := travel (f := f) (X := X) (Y := Y) hx hy
  exact Line.reachable .initial leg (short hx hy) (alive k)

/-- This works for *all* pairs, not just those where one side wins. -/
theorem evaluation (hx : Order xs) (hy : Order ys) (c : Color) :
    WinsFrom c (entry f xs ys X Y) ↔ win f c X Y :=
  ⟨fun w ↦ (realized hx hy).mpr ⟨reachable hx hy,w⟩,fun w ↦ ((realized hx hy).mp w).2⟩

theorem ceiling (f : ι ↪ BoardIndex) (hx : Order xs) (hy : Order ys) :
    2 * count (fun X Y ↦ WinsFrom .black (entry f xs ys X Y)) ≤
    4 ^ Fintype.card ι + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  simp only [evaluation hx hy]
  exact bound f

theorem eight {xs ys : List BoardIndex} (hx : Order xs) (hy : Order ys) :
    count (fun X Y ↦ WinsFrom .black
      (entry (Function.Embedding.refl BoardIndex) xs ys X Y)) ≤ 39203 := by
  simp only [evaluation hx hy]
  exact full

theorem outcome (hx : Order xs) (hy : Order ys) :
    IsLegalStrategy .white (plan f X xs) ∧ IsLegalStrategy .black (plan f Y ys) ∧
      ∀ c, ResultsIn (plan f X xs) (plan f Y ys) .initial (.win c) ↔ win f c X Y := by
  have k := (travel (X := X) (Y := Y) (f := f) hx hy).2
  have book := actual (X := X) (Y := Y) (f := f) hx hy
  refine ⟨legal _ _ _,legal _ _ _,fun c ↦ ?_⟩
  have later : ∀ d, Exec.Uses d (plan f X xs) (plan f Y ys)
      (Line.run .initial (line f X Y xs ys)).previous.length := by
    intro d
    cases d with
    | white => exact after hx hy
    | black =>
      apply Prefix.later (xs := line f Y Y ys ys) _ rfl
      rw [Line.length,time (xs := ys) (ys := ys) rfl,time (hx.size.trans hy.size.symm),hx.size,hy.size]
      simp [Game.initial]
  constructor
  · intro r
    by_contra no
    exact Exec.finish_defense (carry book r)
      (Exec.protect (fun h ↦ no (k.score.mp h)) k.zero) (later _) rfl
  intro w
  exact book.win (legal _ _ _) (legal _ _ _) .initial (short hx hy)
    (later c) k.zero (k.score.mpr w)

end Chess.Transfer.Ranks
