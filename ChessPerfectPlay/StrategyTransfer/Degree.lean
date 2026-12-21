module

public import ChessPerfectPlay.StrategyTransfer.Menus
public import Mathlib

@[expose] public section

/-!
# The comparison graph on two subsets

There is an edge when adding one missing coordinate on the first
side and swapping sides gives the other cell, or conversely.
Its degree at (x,y) equals k - |x| + |y|. Every edge runs between
a degree above k and one at most k.
-/

namespace StrategyTransfer.Matrix
open Finset
universe u
variable {ι : Type u} [DecidableEq ι]

def raise (x z : Finset ι) := ∃ i ∉ x, z = insert i x

theorem change {x z : Finset ι} (h : raise x z) : #z = #x+1 := by
  obtain ⟨_,e,rfl⟩ := h
  exact card_insert_of_notMem e

theorem distinct (x : Finset ι) : ¬raise x x := by
  intro h
  have := change h
  omega

abbrev Cell (ι : Type u) := Finset ι × Finset ι

def edge (p q : Cell ι) :=
  (p.2 = q.1 ∧ raise p.1 q.2) ∨ (p.1 = q.2 ∧ raise q.1 p.2)

theorem sym {p q : Cell ι} (e : edge p q) : edge q p := by
  rcases e with ⟨k,h⟩|⟨k,h⟩
  · exact .inr ⟨k.symm,h⟩
  exact .inl ⟨k.symm,h⟩

theorem Law.across {A B : Finset ι → Finset ι → Prop} (l : Law raise A B)
    {p q : Cell ι} (e : edge p q) (w : B p.1 p.2) : A q.1 q.2 := by
  rcases e with ⟨k,h⟩|⟨k,h⟩
  · rw [←k]; exact l.forward h w
  rw [←k]
  exact l.back h w

theorem identity {p q : Cell ι} (e : edge p q) :
    #p.2 + #q.2 = #p.1 + #q.1 + 1 := by
  rcases e with ⟨k,h⟩|⟨k,h⟩
  · rw [k,change h]; omega
  rw [k,change h]; omega

def deficit (p : Cell ι) := #p.1 < #p.2

theorem across_iff {p q : Cell ι} (e : edge p q) : deficit p ↔ ¬deficit q := by
  have := identity e
  unfold deficit
  omega

variable [Fintype ι]

def neighbors (p : Cell ι) : Finset (Cell ι) :=
  ((p.1ᶜ).image (fun i ↦ (p.2,insert i p.1))) ∪
  (p.2.image (fun i ↦ (p.2.erase i,p.1)))

theorem mem_neighbors {p q : Cell ι} : q ∈ neighbors p ↔ edge p q := by
  rw [neighbors,mem_union]
  constructor
  · rintro (h|h)
    · obtain ⟨i,m,rfl⟩ := mem_image.mp h
      exact .inl ⟨rfl,i,mem_compl.mp m,rfl⟩
    obtain ⟨i,m,rfl⟩ := mem_image.mp h
    exact .inr ⟨rfl,i,notMem_erase _ _,(insert_erase m).symm⟩
  rintro (⟨a,i,b,k⟩|⟨a,i,b,k⟩)
  · exact .inl (mem_image.mpr ⟨i,mem_compl.mpr b,Prod.ext a k.symm⟩)
  right
  refine mem_image.mpr ⟨i,by rw [k]; exact mem_insert_self ..,Prod.ext ?_ a⟩
  exact (congrArg (fun s : Finset ι ↦ s.erase i) k).trans (erase_insert b)

theorem degree (p : Cell ι) : #(neighbors p) = Fintype.card ι - #p.1 + #p.2 := by
  unfold neighbors
  rw [card_union_of_disjoint]
  · rw [card_image_iff.mpr _,card_image_iff.mpr _,card_compl]
    · intro i hi j _ e
      by_contra diff
      have eq : p.2.erase i = p.2.erase j := congrArg Prod.fst e
      exact notMem_erase i p.2 (by rw [eq]; exact mem_erase.mpr ⟨diff,hi⟩)
    · intro i hi j _ e
      by_contra diff
      have eq : insert i p.1 = insert j p.1 := congrArg Prod.snd e
      have h : i ∈ insert j p.1 := eq ▸ mem_insert_self ..
      exact (mem_insert.mp h).elim diff (mem_compl.mp hi)
  rw [disjoint_left]
  intro v h k
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  obtain ⟨j,inside,eq⟩ := mem_image.mp k
  have same : p.2.erase j = p.2 := congrArg Prod.fst eq
  exact notMem_erase j p.2 (by rw [same]; exact inside)

end StrategyTransfer.Matrix
