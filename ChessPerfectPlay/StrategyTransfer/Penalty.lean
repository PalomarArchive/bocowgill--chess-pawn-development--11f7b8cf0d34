module

public import ChessPerfectPlay.StrategyTransfer.Capacity

@[expose] public section

/-! # Count second-player wins, charging extra for a deficit -/

namespace StrategyTransfer.Matrix
open Finset
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {A B : Finset ι → Finset ι → Prop}

noncomputable def count (B : Finset ι → Finset ι → Prop) :=
  #(region (ι := ι) (fun p ↦ B p.1 p.2))

noncomputable def behind (B : Finset ι → Finset ι → Prop) :=
  #(region (ι := ι) (fun p ↦ B p.1 p.2 ∧ deficit p))

theorem Law.imbalance (h : Law raise A B) :
    behind B * (Fintype.card ι + 1) ≤
      #(region (ι := ι) (fun p ↦ A p.1 p.2 ∧ ¬deficit p)) * Fintype.card ι := by
  classical
  apply card_mul_le_card_mul edge
  · intro p hp
    obtain ⟨w,d⟩ := mem_region.mp hp
    have ge : Fintype.card ι + 1 ≤ #(neighbors p) := by
      rw [degree]
      unfold deficit at d
      omega
    refine ge.trans (card_le_card ?_)
    intro q e
    have l := mem_neighbors.mp e
    exact (mem_bipartiteAbove _).mpr ⟨mem_region.mpr ⟨h.across l w,(across_iff l).mp d⟩,l⟩
  · intro p hp
    have ge : #(neighbors p) ≤ Fintype.card ι := by
      have d := (mem_region.mp hp).2
      unfold deficit at d
      have := card_le_univ p.1
      rw [degree]
      omega
    refine (card_le_card ?_).trans ge
    intro q e
    exact mem_neighbors.mpr (sym ((mem_bipartiteBelow _).mp e).2)

theorem Law.penalty (h : Law raise A B) :
    count B * Fintype.card ι + behind B ≤ #(majority ι) * Fintype.card ι := by
  classical
  let clean := region (ι := ι) (fun p ↦ B p.1 p.2 ∧ ¬deficit p)
  let other := region (ι := ι) (fun p ↦ A p.1 p.2 ∧ ¬deficit p)
  have sep : Disjoint clean other := by
    apply disjoint_left.mpr
    intro p a b
    exact h.disjoint (mem_region.mp b).1 (mem_region.mp a).1
  have le : #clean + #other ≤ #(majority ι) := by
    rw [←card_union_of_disjoint sep]
    apply card_le_card
    intro p e
    rcases mem_union.mp e with w|w <;> exact mem_region.mpr (mem_region.mp w).2
  have eq : behind B + #clean = count B :=
    split (fun p ↦ B p.1 p.2) deficit
  have side : behind B * (Fintype.card ι+1) ≤ #other * Fintype.card ι := h.imbalance
  rw [←eq]
  refine le_trans ?_ (Nat.mul_le_mul_right _ le)
  rw [Nat.mul_succ] at side
  rw [add_mul,add_mul]
  omega

theorem Law.ceiling (h : Law raise A B) :
    2 * count B ≤ 4^(Fintype.card ι) + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  rw [←majority_count]
  refine Nat.mul_le_mul_left _ ?_
  by_cases k : Fintype.card ι = 0
  · apply card_le_card
    intro p _
    apply mem_region.mpr
    have := card_le_univ p.2
    unfold deficit
    omega
  exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h.penalty) (by omega)

/-- Sharp in the two-implication model, even without using a single draw. -/
theorem sharp (ι : Type u) [Fintype ι] [DecidableEq ι] :
    ∃ A B : Finset ι → Finset ι → Prop, Law raise A B ∧
      2 * count B = 4^(Fintype.card ι) + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  refine ⟨fun x y ↦ #x < #y,fun x y ↦ ¬#x < #y,?_,majority_count⟩
  constructor
  · exact fun w b ↦ b w
  · intro x y z r b
    have := change r
    omega
  intro x y z r b
  have := change r
  omega

end StrategyTransfer.Matrix
