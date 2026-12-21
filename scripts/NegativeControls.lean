module

import all Solution

/-! The empty reply class and the distinction between abstract sharpness and
an assertion about the concrete game are checked by small Lean controls. -/

open Chess Chess.PawnDevelopment StrategyTransfer.Matrix Finset

example {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Finset ι) :
    ¬raise (univ : Finset ι) Y := by
  rintro ⟨a,h,_⟩
  exact h (mem_univ a)

example {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι ↪ BoardIndex)
    (X : Finset ι) (xs : List ι) (w b : Strategy) :
    ¬opponent f X univ xs w b := by
  rintro ⟨Y,⟨a,h,_⟩,_⟩
  exact h (mem_univ a)

example :
    ¬(∀ (A B : Finset BoardIndex → Finset BoardIndex → Prop),
      Law raise A B → count B ≤ 39202) := by
  intro lower
  obtain ⟨A,B,h,eq⟩ := abstract_ceiling_sharp BoardIndex
  have bound := lower A B h
  have number : 4^(Fintype.card BoardIndex) +
      (2 * Fintype.card BoardIndex).choose (Fintype.card BoardIndex) = 78406 := by decide
  rw [number] at eq
  omega

example :
    ¬Secured (raise (ι := Fin 1)) (fun _ ↦ True) := by
  rw [abstract_menu_characterization _ _ distinct]
  rintro ⟨X,h⟩
  exact distinct X (h X trivial)
