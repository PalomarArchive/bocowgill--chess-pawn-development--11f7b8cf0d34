module

public import ChessPerfectPlay.StrategyTransfer.Degree

@[expose] public section

/-! # The imbalance penalty and a sharp ceiling for the transfer rule -/

namespace StrategyTransfer.Matrix
open Finset
universe u
variable {ι : Type u} [Fintype ι]

section
open Classical

noncomputable def region (P : Cell ι → Prop) := univ.filter P

@[simp] theorem mem_region {p : Cell ι} {P : Cell ι → Prop} : p ∈ region P ↔ P p :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem split (P Q : Cell ι → Prop) :
    #(region (fun p ↦ P p ∧ Q p)) + #(region (fun p ↦ P p ∧ ¬Q p)) = #(region P) := by
  have h := card_filter_add_card_filter_not (s := region P) Q
  have a : (region P).filter Q = region (fun p ↦ P p ∧ Q p) := by ext; simp
  have b : (region P).filter (fun p ↦ ¬Q p) = region (fun p ↦ P p ∧ ¬Q p) := by ext; simp
  rw [a,b] at h
  exact h

noncomputable def majority (ι : Type u) [Fintype ι] :=
  region (ι := ι) (fun p ↦ ¬deficit p)

theorem ties :
    #(region (ι := ι) (fun p ↦ #p.1 = #p.2)) =
      (2 * Fintype.card ι).choose (Fintype.card ι) := by
  let k := Fintype.card ι
  have eq : #(univ.powersetCard k : Finset (Finset (ι ⊕ ι))) = (2*k).choose k := by
    rw [card_powersetCard,card_univ,Fintype.card_sum,two_mul]
  rw [←eq]
  refine card_bij' (fun p _ ↦ p.1.disjSum (p.2ᶜ)) (fun s _ ↦ (s.toLeft,s.toRightᶜ)) ?_ ?_ ?_ ?_
  · intro p hp
    have e := mem_region.mp hp
    refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
    rw [card_disjSum,e,add_comm]
    exact card_compl_add_card _
  · intro s hs
    have e := (mem_powersetCard.mp hs).2
    apply mem_region.mpr
    change #s.toLeft = #(s.toRightᶜ)
    have h : #s.toLeft + #s.toRight = #s := card_toLeft_add_card_toRight
    rw [e] at h
    rw [card_compl]
    dsimp [k] at *
    omega
  · intro p _
    simp
  intro s _
  simp [toLeft_disjSum_toRight]

theorem majority_count :
    2 * #(majority ι) =
      4^(Fintype.card ι) + (2 * Fintype.card ι).choose (Fintype.card ι) := by
  have balance : #(region (ι := ι) deficit) =
      #(region (ι := ι) (fun p ↦ #p.2 < #p.1)) := by
    refine card_bij' (fun p _ ↦ p.swap) (fun q _ ↦ q.swap) ?_ ?_ ?_ ?_
    · intro p h; simp [deficit] at h ⊢; exact h
    · intro p h; simp [deficit] at h ⊢; exact h
    · intros; rfl
    intros; rfl
  have parts : #(region (ι := ι) deficit) + #(majority ι) = 4^(Fintype.card ι) := by
    have h : #(univ : Finset (Cell ι)) = 4^(Fintype.card ι) := by
      rw [card_univ,Fintype.card_prod,Fintype.card_finset,←mul_pow]
      norm_num
    rw [←h]
    have a := split (ι := ι) (fun _ ↦ True) deficit
    have uu : region (ι := ι) (fun _ ↦ True) = univ := by ext; simp
    rw [uu] at a
    simp only [true_and] at a
    exact a
  have rest : #(majority ι) = #(region (ι := ι) (fun p ↦ #p.2 < #p.1)) +
      #(region (ι := ι) (fun p ↦ #p.1 = #p.2)) := by
    have s := split (ι := ι) (fun p ↦ ¬deficit p) (fun p ↦ #p.2 < #p.1)
    have a : (fun p : Cell ι ↦ ¬deficit p ∧ #p.2 < #p.1) =
        (fun p ↦ #p.2 < #p.1) := by funext p; apply propext; unfold deficit; omega
    have b : (fun p : Cell ι ↦ ¬deficit p ∧ ¬#p.2 < #p.1) =
        (fun p ↦ #p.1 = #p.2) := by funext p; apply propext; unfold deficit; omega
    rw [a,b] at s
    exact s.symm
  rw [ties] at rest
  omega

end

end StrategyTransfer.Matrix
