module

public import ChessPerfectPlay.StrategyTransfer.RankMove
public import ChessPerfectPlay.StrategyTransfer.Penalty

@[expose] public section

/-!
# A family of ordinary chess diagrams and its comparison theorem

Choose an injection of coordinates into the eight files. Each side
moves a pawn on each of those files once, in any order. Its subset
records exactly the long pushes. The turn is now White's.
-/

namespace Chess.Transfer.Ranks

open StrategyTransfer.Matrix Finset

universe u
variable {ι : Type u} [DecidableEq ι] {X Y U : Finset ι} {a : ι}
variable (f : ι ↪ BoardIndex)

def lengthOf (X : Finset ι) (a : ι) : Fin 3 := if a ∈ X then 2 else 1

def layout (U X : Finset ι) : Pattern :=
  fun j ↦ if j ∈ U.map f then (if j ∈ X.map f then 2 else 1) else 0

@[simp] theorem file (U X : Finset ι) (a : ι) :
    layout f U X (f a) = if a ∈ U then lengthOf X a else 0 := by
  simp [layout,lengthOf]

theorem more : put (layout f U X) (f a) (lengthOf X a) =
    layout f (insert a U) X := by
  funext j
  by_cases e : j = f a
  · subst j
    simp [put]
  simp [put,e,layout]

variable [Fintype ι]
def army (X : Finset ι) : Pattern := layout f univ X

@[simp] theorem column (X : Finset ι) (a : ι) :
    army f X (f a) = lengthOf X a := by simp [army]

theorem unique : Function.Injective (army f) := by
  intro X Y h
  ext a
  have k := congrFun h (f a)
  simp only [column,lengthOf] at k
  split_ifs at k <;> first | contradiction | tauto

theorem longer : put (army f X) (f a) 2 = army f (insert a X) := by
  funext j
  by_cases e : j = f a
  · subst j
    simp [put,lengthOf]
  simp [put,e,army,layout]

def table (X Y : Finset ι) := diagram (army f X) (army f Y)

theorem injective : Function.Injective (fun p : Cell ι ↦ (table f p.1 p.2).board) := by
  intro p q eq
  have t : field (army f p.1) (army f p.2) = field (army f q.1) (army f q.2) := eq
  exact Prod.ext (unique f (determined t).1) (unique f (determined t).2)

def win (c : Color) (X Y : Finset ι) := Threat c (table f X Y)

theorem transpose (h : a ∉ X) :
    ∃ m, IsLegalPly (table f X Y) m ∧
      ∀ c, Threat c (applyPly (table f X Y) m) ↔ win f c.other Y (insert a X) := by
  have b : army f X (f a) < 2 := by simp [lengthOf,h]
  obtain ⟨e,k⟩ := step (fits _ (army f Y)) b
  rw [longer] at k
  exact ⟨_,e,fun c ↦ (Mirror.threat (c := c)).symm.trans k.score⟩

theorem law : Law raise (win f .white) (win f .black) := by
  constructor
  · exact fun p ↦ Threat.exclusive p
  · rintro x y _ ⟨a,h,rfl⟩ dark
    obtain ⟨m,leg,e⟩ := transpose (Y := y) f h
    apply (e .black).mp
    change Threat .black _ at dark
    cases dark with
    | attack t => exact (show Color.white ≠ .black by decide) t |>.elim
    | mate _ m => exact (m.2 ⟨_,leg⟩).elim
    | defend _ _ _ _ all => exact all _ leg
  rintro x y _ ⟨a,h,rfl⟩ dark
  obtain ⟨m,leg,e⟩ := transpose (Y := y) f h
  exact Threat.attack rfl (by change 0 < 100; decide) leg ((e .white).mpr dark)

/-- Uniformly over the chosen set of k files. -/
theorem bound : 2 * count (win f .black) ≤
    4^(Fintype.card ι) + (2 * Fintype.card ι).choose (Fintype.card ι) :=
  (law f).ceiling

theorem full : count (win (Function.Embedding.refl BoardIndex) .black) ≤ 39203 := by
  have b := bound (Function.Embedding.refl BoardIndex)
  have eq : 4^(Fintype.card BoardIndex) +
      (2 * Fintype.card BoardIndex).choose (Fintype.card BoardIndex) = 78406 := by decide +kernel
  rw [eq] at b
  omega

end Chess.Transfer.Ranks
