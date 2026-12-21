module

public import ChessPerfectPlay.StrategyTransfer.Schedule

@[expose] public section

/-!
# Fixed plans with unknown opposition

On White's own turns only the White entries of its list are read,
and conversely for Black. Every plan is a legal global policy by the
off-line fallback in Prefix.script. The strategy does not need to
know the other list to choose the opening.
-/

namespace Chess.Transfer.Ranks
open Finset Mirror Prefix
universe u
variable {ι : Type u} [DecidableEq ι] {f : ι ↪ BoardIndex}
variable {X Y U V : Finset ι} {g : Game} {xs ys : List ι} {w b : Strategy}

/-- Arbitrary file order. The dummy entries on the other turns
are simply never consulted. -/
def plan (f : ι ↪ BoardIndex) (X : Finset ι) (xs : List ι) := script (line f X X xs xs)

theorem legal (c : Color) (X : Finset ι) (xs : List ι) :
    IsLegalStrategy c (plan f X xs) := legal_script _ _

private theorem pairScripts (u v : List Ply) (hu : u.length = g.previous.length)
    (hv : v.length = g.previous.length) (turn : g.current.turn = .white)
    (eq : xs.length = ys.length) (ok : Line.valid g.current (line f X Y xs ys)) :
    Follows (script (u ++ line f X X xs xs)) (script (v ++ line f Y Y ys ys))
      g (line f X Y xs ys) := by
  induction xs generalizing ys u v g with
  | nil => exact trivial
  | cons a s ih =>
    cases ys with
    | nil => simp at eq
    | cons b t =>
      rw [line,Line.valid_cons,Line.valid_cons] at ok
      obtain ⟨p,q,k⟩ := ok
      rw [line,line,line,Follows,Follows]
      refine ⟨?_,p,?_,q,?_⟩
      · simp only [selectedAction,turn]
        exact given (by rw [←hu]; simp) p
      · have bt : (g.play (push f X a)).current.turn = .black := by
          change g.current.turn.other = _
          rw [turn]; rfl
        simp only [selectedAction,bt]
        exact given (by change (_ ++ _)[g.previous.length+1]? = _; rw [←hv]; simp) q
      have t' : ((g.play (push f X a)).play (mv (push f Y b))).current.turn = .white :=
        (Color.other_other _).trans turn
      let u' := u ++ [push f X a,mv (push f X a)]
      let v' := v ++ [push f Y b,mv (push f Y b)]
      have p' := ih u' v' (by simp [u',hu,Game.play]) (by simp [v',hv,Game.play])
        t' (Nat.succ.inj eq) k
      simpa only [u',v',List.append_assoc,List.cons_append,List.nil_append] using p'

theorem carry {c : Color} {ms : List Ply} (path : Follows w b g ms)
    (res : ResultsIn w b g (.win c)) : ResultsIn w b (Line.run g ms) (.win c) := by
  induction ms generalizing g with
  | nil => exact res
  | cons m ms ih =>
    rw [Line.run_cons]
    exact ih path.2.2 (Prefix.step res path.1 path.2.1)

variable [Fintype ι]

theorem actual (hx : Order xs) (hy : Order ys) :
    Follows (plan f X xs) (plan f Y ys) .initial (line f X Y xs ys) := by
  exact pairScripts (g := .initial) [] [] rfl rfl rfl (hx.size.trans hy.size.symm)
    (travel hx hy).1

theorem after (hx : Order xs) (hy : Order ys) :
    Exec.Uses .white (plan f X xs) b (Line.run .initial (line f X Y xs ys)).previous.length := by
  apply later (xs := line f X X xs xs) _ rfl
  rw [Line.length,time (xs := xs) (ys := xs) rfl,time (hx.size.trans hy.size.symm)]
  simp [Game.initial]

theorem punish (hx : Order xs) (hy : Order ys) (leg : IsLegalStrategy .black b)
    (on : Follows (plan f X xs) b .initial (line f X Y xs ys)) (r : win f .white X Y) :
    ResultsIn (plan f X xs) b .initial (.win .white) := by
  have k := (travel (X := X) (Y := Y) (f := f) hx hy).2
  exact on.win (legal _ _ _) leg .initial (short hx hy) (after hx hy) k.zero (k.score.mpr r)

theorem avoid (hx : Order xs) (hy : Order ys)
    (on : Follows (plan f X xs) b .initial (line f X Y xs ys)) (r : ¬win f .black X Y) :
    ¬ ResultsIn (plan f X xs) b .initial (.win .black) := by
  intro loss
  have k := (travel (X := X) (Y := Y) (f := f) hx hy).2
  exact Exec.finish_defense (carry on loss)
    (Exec.protect (fun h ↦ r (k.score.mp h)) k.zero) (after hx hy) rfl

end Chess.Transfer.Ranks
