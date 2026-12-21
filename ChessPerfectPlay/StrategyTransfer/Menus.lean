module

public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.ByContra

@[expose] public section

/-!
# How much of a reply menu is covered by a single transferable move?

Rows and columns refer to choices of the two players. They need not
be simultaneous in actual play. B denotes a strict win for the second
player at the resulting position, A a strict win for the first.
Neither predicate need hold in a given cell.
-/

namespace StrategyTransfer.Matrix
universe u
variable {X : Type u} {step A B : X → X → Prop} {menu : X → Prop}

/-- A legal extension of one opening to another transposes the actors.
Either Black win gives the opposite White win. -/
structure Law (step A B : X → X → Prop) : Prop where
  disjoint : ∀ {x y}, A x y → B x y → False
  forward : ∀ {x y z}, step x z → B x y → A y z
  back : ∀ {x y z}, step x z → B y z → A x y

def Cone (step : X → X → Prop) (menu : X → Prop) :=
  ∃ x, ∀ z, menu z → step x z

/-- Either the original row is safe against the whole menu, or a
specific menu entry wins outright as a row against the whole menu. -/
theorem Law.fork (l : Law step A B) {x : X} (h : ∀ z, menu z → step x z) :
    (∀ y, menu y → ¬B x y) ∨ ∃ y, menu y ∧ ∀ z, menu z → A y z := by
  by_cases e : ∃ y, menu y ∧ B x y
  · obtain ⟨y,t,b⟩ := e
    exact .inr ⟨y,t,fun z m ↦ l.forward (h z m) b⟩
  exact .inl (fun y hy bad ↦ e ⟨y,hy,bad⟩)

def Secured (step : X → X → Prop) (menu : X → Prop) :=
  ∀ A B, Law step A B → ∃ x, ∀ y, menu y → ¬B x y

/-- Sharp *as a consequence of this axiom alone*. In a countertable
every row has one loss against a menu column. Every other cell is a win.
There is no suggestion such a table has to occur in the actual game. -/
theorem criterion (irrefl : ∀ x, ¬step x x) :
    Secured step menu ↔ Cone step menu := by
  constructor
  · intro guaranteed
    by_contra no
    unfold Cone at no
    have choice (x : X) : ∃ z, menu z ∧ ¬step x z := by
      by_contra! fail
      exact no ⟨x,fail⟩
    choose g mem miss using choice
    classical
    let f : X → X := fun x ↦ if menu x then x else g x
    have inside (x : X) : menu (f x) := by
      unfold f
      split
      · assumption
      exact mem x
    have fixed (x : X) : f (f x) = f x := by exact ite_eq_left (inside x)
    have absent (x : X) : ¬step x (f x) := by
      unfold f
      split
      · exact irrefl x
      exact miss x
    have ex {x y z : X} (e : step x z) (p : f x = y) (q : f y = z) : False :=
      absent x (by rw [←fixed x,p,q]; exact e)
    have table : Law step (fun a b ↦ f a ≠ b) (fun a b ↦ f a = b) :=
      ⟨fun ne eq ↦ ne eq,fun e p q ↦ ex e p q,fun e q p ↦ ex e p q⟩
    obtain ⟨x,h⟩ := guaranteed _ _ table
    exact h _ (inside x) rfl
  rintro ⟨x,h⟩ A B law
  rcases law.fork h with safe|⟨y,_,win⟩
  · exact ⟨x,safe⟩
  exact ⟨y,fun z m ↦ law.disjoint (win z m)⟩

end StrategyTransfer.Matrix
