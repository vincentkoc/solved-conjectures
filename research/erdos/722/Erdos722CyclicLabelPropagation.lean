import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.Perm.Basic

/-! A partial intertwining relation determines all labels from the vertices
without predecessors, whenever the relabelling has no small invariant set. -/
namespace Erdos722.CyclicPacking
open Finset Equiv
noncomputable section

def LongCycles {Y : Type*} (τ : Perm Y) (k : ℕ) : Prop :=
  ∀ C : Finset Y,C.Nonempty → C.card≤k → C.map τ.toEmbedding≠C

theorem determined_on_union {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A B : Finset X) (f : X → X) (onto : A.image f=B) (τ : Perm Y) (long : LongCycles τ (A∩B).card)
    (g h : X → Y) (left : ∀ x∈A,g (f x)=τ (g x)) (right : ∀ x∈A,h (f x)=τ (h x))
    (heads : ∀ x∈A\B,g x=h x) : ∀ x∈A∪B,g x=h x := by
  classical
  let E := (A∪B).filter (fun x => g x≠h x)
  have inB : E⊆B := by
    intro x hx
    obtain ⟨mem,ne⟩ := mem_filter.mp hx
    rcases mem_union.mp mem with a|b
    · by_contra out
      exact ne (heads x (mem_sdiff.mpr ⟨a,out⟩))
    · exact b
  have pred : E⊆(E∩A).image f := by
    intro y hy
    have m := inB hy
    rw [←onto] at m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    have different := (mem_filter.mp hy).2
    rw [left x hx,right x hx] at different
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨mem_filter.mpr
      ⟨mem_union_left _ hx,fun eq => different (congrArg τ eq)⟩,hx⟩,rfl⟩
  have full : E∩A=E := eq_of_subset_of_card_le inter_subset_left ((card_le_card pred).trans card_image_le)
  have inA : E⊆A := fun _ hx => (mem_inter.mp (full.symm ▸ hx)).2
  rw [full] at pred
  have stable : E.image f=E := (eq_of_subset_of_card_le pred card_image_le).symm
  have invariant : (E.image g).map τ.toEmbedding=E.image g := calc
    _ = (E.image f).image g := by
      rw [map_eq_image,image_image,image_image]
      exact image_congr fun x hx => (left x (inA hx)).symm
    _ = _ := by rw [stable]
  intro x hx
  by_contra ne
  have hit : E.Nonempty := ⟨x,mem_filter.mpr ⟨hx,ne⟩⟩
  exact long _ (hit.image g) (card_image_le.trans (card_le_card (subset_inter inA inB))) invariant

#print axioms LongCycles
#print axioms determined_on_union
end
end Erdos722.CyclicPacking
