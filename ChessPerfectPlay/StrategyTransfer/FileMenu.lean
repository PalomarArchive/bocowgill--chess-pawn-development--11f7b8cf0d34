module

public import ChessPerfectPlay.StrategyTransfer.FileBook

@[expose] public section

/-!
# A nonloss strategy against a whole class of adaptive pawn openings

Fix a set of files and a subset U designated for double advances. The
opponent can choose any one further file for a double, can advance the
selected pawns once in any order and then play without restriction.
Only the response on the specified White line matters. The order of
the White plan can even be chosen after the set of its doubles.
-/

namespace Chess.Transfer.Ranks

open Finset StrategyTransfer.Matrix Prefix
universe u
variable {ι : Type u} [DecidableEq ι] [Fintype ι]
variable {f : ι ↪ BoardIndex} {U X Y : Finset ι} {b : Strategy} {xs ys : List ι}

def Replies (f : ι ↪ BoardIndex) (X : Finset ι) (xs : List ι) (U : Finset ι) (b : Strategy) :=
  ∃ Y, raise U Y ∧ ∃ ys, Order ys ∧ Follows (plan f X xs) b .initial (line f X Y xs ys)

def Holds (f : ι ↪ BoardIndex) (X U : Finset ι) :=
  ∀ xs, Order xs → ∀ b, IsLegalStrategy .black b → Replies f X xs U b →
    ∃ o, ResultsIn (plan f X xs) b .initial o ∧ o ≠ .win .black

def Sweeps (f : ι ↪ BoardIndex) (X U : Finset ι) :=
  ∀ xs, Order xs → ∀ b, IsLegalStrategy .black b → Replies f X xs U b →
    ResultsIn (plan f X xs) b .initial (.win .white)

theorem populated (hx : Order xs) (hy : Order ys) (r : raise U Y) :
    IsLegalStrategy .black (plan f Y ys) ∧ Replies f X xs U (plan f Y ys) :=
  ⟨legal _ _ _,Y,r,ys,hy,actual hx hy⟩

/-- The result holds uniformly across all file orderings on both sides. -/
theorem either_way (f : ι ↪ BoardIndex) (U : Finset ι) :
    Holds f U U ∨ ∃ X, raise U X ∧ Sweeps f X U := by
  rcases (law f).fork (menu := raise U) (fun _ e ↦ e) with safe|⟨X,r,sweep⟩
  · left
    rintro xs hx b leg ⟨Y,yr,ys,hy,on⟩
    obtain ⟨o,res⟩ := result_exists (legal _ _ _) leg .initial .initial
      (w := plan f U xs)
    exact ⟨o,res,fun bad ↦ avoid hx hy on (safe _ yr) (bad ▸ res)⟩
  right
  refine ⟨X,r,?_⟩
  rintro xs hx b leg ⟨Y,yr,ys,hy,on⟩
  exact punish hx hy leg on (sweep _ yr)

/-- Only the k-|U|+1 listed White plans need to be met by the opponent.
Nothing is stipulated for any later move or on other branches. -/
theorem reserve_policy (f : ι ↪ BoardIndex) (U : Finset ι) (xs : List ι) (hx : Order xs) :
    ∃ X, (X = U ∨ raise U X) ∧ IsLegalStrategy .white (plan f X xs) ∧
      ∀ b, IsLegalStrategy .black b → Replies f X xs U b →
        ∃ o, ResultsIn (plan f X xs) b .initial o ∧ o ≠ .win .black := by
  rcases either_way f U with h|⟨X,r,w⟩
  · exact ⟨U,.inl rfl,legal _ _ _,h _ hx⟩
  exact ⟨X,.inr r,legal _ _ _,fun b k e ↦ ⟨_,w xs hx b k e,by simp⟩⟩

/-- Losing the original plan to any one full pawn deployment Y
supplies a winning row Y against every member of the menu. -/
theorem counter (hx : Order xs) (hy : Order ys)
    (on : Follows (plan f U xs) b .initial (line f U Y xs ys))
    (loss : ResultsIn (plan f U xs) b .initial (.win .black)) : Sweeps f Y U := by
  have dark : win f .black U Y := Classical.byContradiction fun safe ↦ avoid hx hy on safe loss
  rintro u hu z leg ⟨Z,m,v,hv,k⟩
  exact punish hu hv leg k ((law f).forward m dark)

/-- A condition on every putative Black-winning strategy, expressed
in the original game. No assertion that such a strategy exists. -/
theorem obstruction (f : ι ↪ BoardIndex) (U : Finset ι)
    (leg : IsLegalStrategy .black b)
    (wins : ∀ w, IsLegalStrategy .white w → ResultsIn w b .initial (.win .black)) :
    (∀ xs, Order xs → ¬Replies f U xs U b) ∨
    ∃ X, raise U X ∧ Sweeps f X U ∧ ∀ xs, Order xs → ¬Replies f X xs U b := by
  by_cases hit : ∃ xs, Order xs ∧ Replies f U xs U b
  · obtain ⟨xs,hx,X,r,ys,hy,on⟩ := hit
    have a := counter hx hy on (wins _ (legal _ _ _))
    refine .inr ⟨X,r,a,?_⟩
    intro v hv reply
    have e := (a _ hv _ leg reply).unique (wins _ (legal _ _ _))
    contradiction
  exact .inl (fun xs hx h ↦ hit ⟨xs,hx,h⟩)

end Chess.Transfer.Ranks
